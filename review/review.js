const $ = id => document.getElementById(id);
const game = await fetch("course.json", { cache: "no-cache" })
  .then(response => {
    if (!response.ok) throw new Error(String(response.status));
    return response.json();
  })
  .catch(() => null);

function readGame() {
  const raw = localStorage.getItem("game_progress");
  const games = raw ? JSON.parse(raw).games : {};
  const key = Object.keys(games ?? {}).find(name => name.toLowerCase() === game.gameId);
  return games?.[key]?.data ?? {};
}

function refresh() {
  let history;
  try {
    history = readGame();
  } catch {
    $("summary").textContent = "无法读取本机学习记录。仍可从目录打开关卡。";
    history = null;
  }
  const enriched = game.levels.map(level => {
    const saved = history?.[level.world]?.[level.number];
    const done = saved?.completed === true;
    const hinted = Array.isArray(saved?.help) && saved.help.length > 0;
    const attempted = Boolean(saved?.proof?.length || saved?.code?.trim?.() || hinted);
    return { ...level, done, hinted, state: done ? "done" : attempted ? "unfinished" : "new" };
  });
  const total = enriched.length;
  const done = enriched.filter(item => item.done).length;
  const partial = enriched.filter(item => item.state === "unfinished").length;
  if (history) $("summary").textContent = `已通关 ${done} 关，另有 ${partial} 关正在练习。`;
  $("fraction").textContent = `${done} / ${total} 关`;
  $("progress").max = total;
  $("progress").value = done;
  const query = $("query").value.trim().toLowerCase();
  const selected = $("state").value;
  const matches = enriched.filter(level =>
    (!$("world").value || level.world === $("world").value) &&
    (!$("mode").value || level.mode === $("mode").value) &&
    (selected === "all" || (selected === "hinted" ? level.hinted : level.state === selected)) &&
    [level.title, level.objective, level.statement, level.id, level.worldTitle].some(s => s.toLowerCase().includes(query))
  );
  $("matches").textContent = matches.length ? `显示 ${matches.length} 关` : "没有匹配的关卡，可调整搜索词或筛选条件。";
  const fragment = document.createDocumentFragment();
  for (const [world, label] of Object.entries(game.worlds)) {
    const levels = matches.filter(level => level.world === world);
    if (!levels.length) continue;
    const heading = document.createElement("h2");
    heading.textContent = label;
    const list = document.createElement("ol");
    for (const level of levels) {
      const row = document.createElement("li");
      const link = document.createElement("a");
      link.href = `/${game.gameId}/${encodeURIComponent(world.toLowerCase())}/${level.number}`;
      link.textContent = `第 ${level.number} 关 · ${level.title}`;
      const status = document.createElement("span");
      status.className = level.done ? "status done" : "status";
      status.textContent = { done: "已通关", unfinished: "练习中", new: "未开始" }[level.state] + (level.hinted ? " · 看过提示" : "");
      const target = document.createElement("p");
      target.className = "target";
      target.textContent = level.objective;
      row.append(link, status, target);
      list.append(row);
    }
    fragment.append(heading, list);
  }
  $("list").replaceChildren(fragment);
}

if (game) {
  $("course").hidden = false;
  $("back").hidden = false;
  $("back").href = "/" + game.gameId;
  for (const [world, title] of Object.entries(game.worlds)) $("world").add(new Option(title, world));
  $("filters").addEventListener("submit", event => event.preventDefault());
  $("filters").addEventListener("input", refresh);
  window.addEventListener("pageshow", refresh);
  window.addEventListener("storage", event => { if (!event.key || event.key === "game_progress") refresh(); });
  refresh();
} else {
  $("summary").textContent = "课程目录读取失败。请检查游戏构建结果并刷新。";
}
