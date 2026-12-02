#!/usr/bin/env bash
set -euo pipefail

destination="${1:?Expected a new directory for the lean4game checkout}"
revision="$(cat "$(dirname "${BASH_SOURCE[0]}")/lean4game-revision")"
[[ "$revision" =~ ^[0-9a-f]{40}$ ]]
mkdir "$destination"
git -C "$destination" init --quiet
git -C "$destination" remote add origin https://github.com/leanprover-community/lean4game.git
git -C "$destination" fetch --quiet --depth 1 origin "$revision"
git -C "$destination" checkout --quiet --detach FETCH_HEAD
test "$(git -C "$destination" rev-parse HEAD)" = "$revision"
