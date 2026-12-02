#!/usr/bin/env bash
# Run against the same release of the upstream client used by the Dev Container.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
work="$(mktemp -d)"
runtime="$work/leangame"
git clone --quiet --depth 1 --branch v4.36.0 https://github.com/leanprover-community/lean4game.git "$runtime"
test "$(git -C "$runtime" rev-parse HEAD)" = 8e19f0f298cf34654a5c7d68482987b44296e010
ln -s "$root" "$work/lean-odyssey"
(cd "$runtime" && CYPRESS_INSTALL_BINARY=0 npm ci --no-audit --no-fund)
node "$root/scripts/install-review.mjs" "$runtime/client/public" lean-odyssey
npm install --prefix "$work/browser" --no-audit --no-fund @playwright/cli@0.1.19
cli="$work/browser/node_modules/.bin/playwright-cli"
export HOST=127.0.0.1 PORT=18741
(cd "$runtime" && exec npm run start:server) > "$work/server.log" 2>&1 &
backend=$!
(cd "$runtime" && exec npm --workspace client run dev -- --host 127.0.0.1 --port 18740 --strictPort) > "$work/client.log" 2>&1 &
frontend=$!
cleanup() {
  "$cli" -s=odyssey-ci close || true
  kill "$backend" "$frontend" 2>/dev/null || true
}
trap cleanup EXIT
for attempt in {1..60}; do
  if curl -fsS http://127.0.0.1:18740/api/data/local/lean-odyssey/game >/dev/null 2>&1; then break; fi
  if ! kill -0 "$backend" "$frontend" 2>/dev/null; then cat "$work"/{server,client}.log; exit 1; fi
  sleep 1
done
curl -fsS http://127.0.0.1:18740/odyssey-review/course.json >/dev/null
"$cli" -s=odyssey-ci open http://127.0.0.1:18740/g/local/lean-odyssey --browser chrome
"$cli" -s=odyssey-ci run-code --filename "$root/scripts/browser-smoke.js"
"$cli" -s=odyssey-ci run-code --filename "$root/scripts/review-smoke.js"
"$cli" -s=odyssey-ci run-code --filename "$root/scripts/progress-smoke.js"
"$cli" -s=odyssey-ci run-code --filename "$root/scripts/modes-smoke.js"
"$cli" -s=odyssey-ci run-code --filename "$root/scripts/goals-smoke.js"
