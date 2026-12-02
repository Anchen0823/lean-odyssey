#!/usr/bin/env bash
# Package the committed Lean sources and the four Lake directories used by the game.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
output="$(realpath -m "${1:?Provide the output ZIP path}")"
mkdir -p "$(dirname "$output")"
stage="$(mktemp -d "$(dirname "$output")/.odyssey-package.XXXXXX")"
trap 'rm -rf -- "$stage"' EXIT
archive="$stage/game.zip"
cd "$root"
git -c core.quotepath=false ls-files -- '*.lean' '.i18n/**' 'images/**' lean-toolchain lake-manifest.json |
  zip -q "$archive" -@
zip -qr "$archive" .lake/config .lake/build .lake/gamedata .lake/packages \
  -x '*/.git' '*/.git/*'
zip -T "$archive"
mv -f -- "$archive" "$output"
sha256sum "$output"
