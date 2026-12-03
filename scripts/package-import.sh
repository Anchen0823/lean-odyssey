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
git -c core.quotepath=false ls-files -- '*.lean' '.i18n/**' 'images/**' 'review/**' 'curriculum/**' client/WorldMapViewport.tsx scripts/install-review.mjs scripts/install-practice-hook.mjs scripts/install-world-map.mjs LICENSE lean-toolchain lake-manifest.json |
  zip -q "$archive" -@
zip -qr "$archive" .lake/config .lake/build .lake/gamedata .lake/packages \
  -x '*/.git' '*/.git/*'
# Lake verifies each dependency's Git revision even when building is disabled.
# Generate portable shallow records from the locked public sources. Local repository
# configuration, reflogs, templates and fetch paths are never copied into the package.
python3 -c 'import json; from pathlib import Path
for p in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    if p["type"] == "git":
        print(p["name"], p["rev"], p["url"], sep="\t")' > "$stage/dependencies.tsv"
while IFS=$'\t' read -r name revision url; do
  package="$root/.lake/packages/$name"
  test "$(git -C "$package" rev-parse HEAD)" = "$revision"
  record="$stage/.lake/packages/$name"
  git init -q --template= "$record"
  git -C "$record" -c core.logAllRefUpdates=false fetch -q --depth=1 --no-tags --no-write-fetch-head "$package" "$revision"
  git -C "$record" -c core.logAllRefUpdates=false update-ref --no-deref HEAD "$revision"
  git -C "$record" read-tree "$revision"
  git -C "$record" remote add origin "$url"
done < "$stage/dependencies.tsv"
(cd "$stage" && zip -qr "$archive" .lake/packages)
zip -T "$archive"
mv -f -- "$archive" "$output"
sha256sum "$output"
