const DAY_MS = 24 * 60 * 60 * 1000;

export function practicePrefix(gameId) {
  return "odyssey-practice:v1:" + gameId.toLowerCase() + ":";
}

export function practiceKey(gameId, level, kind) {
  return practicePrefix(gameId) + level.world.toLowerCase() + ":" + level.number + ":" + kind;
}

function readNumber(storage, key) {
  try {
    const value = Number(storage.getItem(key));
    return Number.isSafeInteger(value) && value > 0 ? value : 0;
  } catch {
    return 0;
  }
}

export function practiceQueue(levels, { storage, gameId, world = "", now = Date.now() }) {
  const byId = new Map(levels.map(level => [level.id, level]));
  const picks = [];
  for (const level of levels) {
    if (level.locked || (world && level.world !== world)) continue;
    const lastError = readNumber(storage, practiceKey(gameId, level, "error"));
    const reviewed = readNumber(storage, practiceKey(gameId, level, "reviewed"));
    let rank;
    let reason;
    if (lastError > reviewed) {
      rank = 0;
      reason = level.done ? "通关前后曾有 Lean 报错，重新尝试这一步。" : "这关最近一次有报错记录，可回去修改证明。";
    } else if (reviewed && now - reviewed < 7 * DAY_MS) {
      continue;
    } else if (level.state === "unfinished") {
      rank = 1;
      reason = "已有未完成的证明，可接着上次的目标练习。";
    } else if (level.hinted) {
      rank = 2;
      reason = "曾展开提示，可以尝试独立复述证明。";
    } else if (reviewed) {
      rank = 3;
      reason = "距上次复习至少七天，可检验是否仍记得证明。";
    } else if (!level.done && level.prerequisites.every(id => byId.get(id)?.done)) {
      rank = 4;
      reason = "建议先修已完成，可用新题检验掌握情况。";
    } else {
      continue;
    }
    picks.push({ level, rank, reason, lastError, reviewed });
  }
  picks.sort((a, b) => a.rank - b.rank || (a.rank === 0 ? b.lastError - a.lastError : a.reviewed - b.reviewed));
  return picks.slice(0, 3);
}
