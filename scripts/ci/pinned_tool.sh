#!/usr/bin/env bash
# pinned_tool.sh DIR TOOL... — put each tool's binary in DIR, at the version pinned in pinned_tools.txt and checked against
# the digest its project published with that release. Prints each tool's own version line.
#
# A check that fetches its tool at whatever version is current can change under every open PR at once. 2026-12-07: the
# actionlint step (rhysd/actionlint, pinned by commit) built its image from `koalaman/shellcheck-alpine:stable`; ShellCheck
# 0.12.0 reached that image that morning, and its two new checks failed pr-tests on every tooling PR, for lines none of them
# had changed. Here a new version comes in only by a PR that changes its line in pinned_tools.txt (version, address and
# digest together), and that PR's own run shows the repository passes it.
#
# PINNED_TOOLS names another table (the tests). Linux x86-64 archives: the hosted runners.
set -euo pipefail

if [ "$#" -lt 2 ]; then echo "usage: pinned_tool.sh DIR TOOL..." >&2; exit 2; fi
dir=$1; shift
table=${PINNED_TOOLS:-"$(dirname "$0")/pinned_tools.txt"}
mkdir -p "$dir"

for want in "$@"; do
  case "$want" in ''|*[!a-z0-9-]*) echo "pinned_tool.sh: '$want' is not a tool name" >&2; exit 2 ;; esac
  # a line: name version url sha256 member (the binary's path inside the .tar.gz); `#` starts a comment
  line="$(grep -E "^${want}[[:space:]]" "$table" || true)"
  if [ -z "$line" ] || [ "$(printf '%s\n' "$line" | wc -l)" -ne 1 ]; then
    echo "pinned_tool.sh: no single pin for '$want' in $table" >&2; exit 2
  fi
  read -r name version url sum member <<< "$line"
  case "$url" in https://*) ;; *) echo "pinned_tool.sh: $name: $url is not https" >&2; exit 2 ;; esac
  tmp="$(mktemp -d)"
  curl --proto '=https' --tlsv1.2 -sSfL --retry 3 -o "$tmp/archive" "$url"
  if ! echo "$sum  $tmp/archive" | sha256sum -c --quiet - >/dev/null 2>&1; then
    echo "pinned_tool.sh: $name $version: $url is not the archive pinned here (its sha256 is $(sha256sum "$tmp/archive" | cut -d' ' -f1), the pin says $sum)" >&2
    rm -rf "$tmp"; exit 1
  fi
  tar -xzf "$tmp/archive" -C "$tmp" "$member"
  install -m 0755 "$tmp/$member" "$dir/$name"
  rm -rf "$tmp"
  # the binary's own word for its version, so the log shows what ran and a line whose version column is wrong fails here
  said="$("$dir/$name" --version 2>&1 || true)"
  if ! line="$(grep -F -m1 -- "$version" <<< "$said")"; then
    echo "pinned_tool.sh: $name: the pin says $version, the binary says: $said" >&2
    rm -f "$dir/$name"; exit 1
  fi
  echo "$name $version: $line"
done
