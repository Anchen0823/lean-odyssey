import { practiceKey, practicePrefix, practiceQueue } from './practice.mjs';

const $ = id => document.getElementById(id);
const game = await fetch("course.json", { cache: "no-cache" })
  .then(response => {
    if (!response.ok) throw new Error(String(response.status));
    return response.json();
  })
  .catch(() => null);
const levelsById = new Map(game?.levels.map(level => [level.id, level]));

function readGame() {
  const raw = localStorage.getItem("game_progress");
  const games = raw ? JSON.parse(raw).games : {};
  const key = Object.keys(games ?? {}).find(name => name.toLowerCase() === game.gameId);
  return games?.[key] ?? {};
}

function levelUrl(level) {
  return `/${game.gameId}/${encodeURIComponent(level.world.toLowerCase())}/${level.number}`;
}

function practiceStore() {
  try { return window.localStorage; } catch { return null; }
}

function showPractice(levels) {
  const storage = practiceStore();
  const queue = practiceQueue(levels, { storage, gameId: game.gameId, world: $("practice-world").value });
  const items = queue.map(({ level, reason }) => {
    const row = document.createElement("li");
    const link = document.createElement("a");
    link.href = levelUrl(level);
    link.textContent = level.worldTitle + " · " + level.title;
    const detail = document.createElement("p");
    detail.className = "target";
    detail.textContent = reason;
    row.append(link, detail);
    if (level.done && storage) {
      const button = document.createElement("button");
      button.type = "button";
      button.textContent = "已复习";
      button.setAttribute("aria-label", "标记已复习：" + level.title);
      button.addEventListener("click", () => {
        try {
          storage.setItem(practiceKey(game.gameId, level, "reviewed"), String(Date.now()));
        } catch {
          $("practice-status").textContent = "浏览器未能保存复习日期。";
          return;
        }
        showPractice(levels);
        $("practice-status").textContent = "已记录「" + level.title + "」的复习日期。七天后可再次安排。";
        $("practice-world").focus();
      });
      row.append(button);
    }
    return row;
  });
  $("practice-list").replaceChildren(...items);
  $("practice-status").textContent = queue.length
    ? "本次推荐 " + queue.length + " 关。"
    : "这个范围内暂无可复习的已解锁关卡。";
}

function initPractice() {
  const focus = $("practice-world");
  for (const [world, title] of Object.entries(game.worlds)) focus.add(new Option(title, world));
  const key = practicePrefix(game.gameId) + "focus";
  try {
    const saved = practiceStore()?.getItem(key);
    if (saved && Object.hasOwn(game.worlds, saved)) focus.value = saved;
  } catch { /* Keep the default world selection. */ }
  focus.addEventListener("change", () => {
    try { practiceStore()?.setItem(key, focus.value); } catch { /* Keep the current session selection. */ }
    refresh();
  });
}

function showSkills(levels) {
  const byId = new Map(levels.map(level => [level.id, level]));
  const requirements = level => level.prerequisites.map(id => byId.get(id));
  const ready = level => requirements(level).every(parent => parent.done);
  const skill = byId.get($("skill").value);
  const status = level => {
    if (level.done) return "已掌握";
    if (level.locked) return "尚未解锁";
    if (level.state === "unfinished") return "练习中";
    return ready(level) ? "可开始" : "建议先学前置";
  };

  const next = levels.find(level => !level.locked && level.state === "unfinished")
    ?? levels.find(level => !level.locked && !level.done && ready(level));
  $("resume").hidden = !next;
  if (next) {
    $("next-action").textContent = next.state === "unfinished" ? "继续练习" : "学习下一关";
    $("next-action").href = levelUrl(next);
    $("next-title").textContent = `${next.worldTitle} · ${next.title}`;
  }

  const parents = requirements(skill);
  $("skill-status").textContent = `${status(skill)} · 已完成 ${parents.filter(parent => parent.done).length} / ${parents.length} 项建议先修。`;
  $("enter-skill").hidden = Boolean(skill.locked);
  $("enter-skill").href = levelUrl(skill);
  if (skill.locked) $("skill-status").textContent += "游戏规则要求先完成" + skill.locked + "。";
  function showBranches(target, nodes, fallback) {
    const buttons = nodes.map(level => {
      const button = document.createElement("button");
      button.type = "button";
      button.dataset.level = level.id;
      button.textContent = `${level.title} · ${status(level)}`;
      return button;
    });
    const focused = document.activeElement?.dataset.level;
    target.replaceChildren(...(buttons.length ? buttons : [fallback]));
    if (focused) buttons.find(button => button.dataset.level === focused)?.focus();
  }
  showBranches($("parents"), parents, "可从本关开始。");
  showBranches($("children"), levels.filter(level => level.prerequisites.includes(skill.id)), "本条学习路径已到末关。");
}

function searchTheorems() {
  const terms = $("theorem-query").value.trim().toLowerCase().split(/\s+/).filter(Boolean);
  const matches = terms.length ? game.theorems.filter(theorem => {
    const worlds = theorem.lessons.map(id => levelsById.get(id)?.worldTitle);
    const text = [theorem.name, theorem.description, theorem.category, theorem.statement, ...worlds].join(" ").toLowerCase();
    return terms.every(term => text.includes(term));
  }) : [];
  $("theorem-count").textContent = terms.length
    ? (matches.length ? `找到 ${matches.length} 条定理` : "没有匹配的定理，可试试中文概念或 Lean 名称。")
    : `可检索本课程引入的 ${game.theorems.length} 条定理。`;
  const items = matches.map(theorem => {
    const item = document.createElement("li");
    const name = document.createElement("strong");
    name.textContent = theorem.name;
    const signature = document.createElement("code");
    signature.textContent = theorem.statement;
    const description = document.createElement("p");
    description.textContent = theorem.description;
    item.append(name, signature, description);
    for (const id of theorem.lessons) {
      const lesson = levelsById.get(id);
      const button = document.createElement("button");
      button.type = "button";
      button.dataset.level = id;
      button.textContent = `${lesson.worldTitle} · 第 ${lesson.number} 关`;
      item.append(button);
    }
    if (theorem.docs) {
      const docs = document.createElement("a");
      docs.href = theorem.docs;
      docs.textContent = "Mathlib 在线文档";
      item.append(docs);
    }
    return item;
  });
  $("theorem-results").replaceChildren(...items);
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
    const saved = history?.data?.[level.world]?.[level.number];
    const done = saved?.completed === true;
    const hinted = Array.isArray(saved?.help) && saved.help.length > 0;
    const attempted = Boolean(saved?.proof?.length || saved?.code?.trim?.() || hinted);
    return { ...level, done, hinted, state: done ? "done" : attempted ? "unfinished" : "new" };
  });
  // Match the level nodes in the pinned lean4game WorldTree for regular difficulty.
  if ((history?.difficulty ?? 2) >= 2) {
    const missingWorlds = new Set(enriched.filter(level => !level.done).map(level => level.world));
    for (const level of enriched) {
      if (level.done) continue;
      if (level.number === 1) {
        level.locked = game.edges.filter(([parent, child]) => child === level.world && missingWorlds.has(parent))
          .map(([parent]) => "「" + game.worlds[parent] + "」").join("、");
      } else if (!history?.data?.[level.world]?.[level.number - 1]?.completed) {
        level.locked = "本世界第 " + (level.number - 1) + " 关";
      }
    }
  }
  showSkills(enriched);
  showPractice(enriched);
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
      const link = document.createElement(level.locked ? "strong" : "a");
      if (!level.locked) link.href = levelUrl(level);
      link.textContent = `第 ${level.number} 关 · ${level.title}`;
      const status = document.createElement("span");
      status.className = level.done ? "status done" : "status";
      status.textContent = { done: "已通关", unfinished: "练习中", new: "未开始" }[level.state] + (level.hinted ? " · 看过提示" : "") + (level.locked ? " · 尚未解锁" : "");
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

  for (const [world, title] of Object.entries(game.worlds)) {
    const group = document.createElement("optgroup");
    group.label = title;
    for (const level of game.levels.filter(level => level.world === world)) {
      group.append(new Option(`${level.number} · ${level.title}`, level.id));
    }
    $("skill").append(group);
  }
  $("skill").addEventListener("change", refresh);
  $("theorem-query").addEventListener("input", searchTheorems);
  $("theorem-results").addEventListener("click", event => {
    const id = event.target.closest("button[data-level]")?.dataset.level;
    if (!id) return;
    $("skill").value = id;
    $("skills").open = true;
    refresh();
    $("skill").focus();
  });
  if (game.version?.schemaVersion === 1) {
    const releases = game.version.compatibleWith.map(item => item.version + "（" + item.levels + " 关）");
    $("release-info").textContent = "当前课程 " + game.version.courseVersion + "。已核验 "
      + releases.join("、") + " 的关卡坐标和原题面。相同游戏地址可继续使用已有存档。";
  } else {
    $("version").hidden = true;
  }
  initPractice();
  searchTheorems();
  $("skills").addEventListener("click", event => {
    const id = event.target.closest("button[data-level]")?.dataset.level;
    if (!id) return;
    $("skill").value = id;
    refresh();
    $("skill").focus();
  });
  function openLinkedPanel() {
    if (location.hash === "#practice") $("practice").open = true;
    if (location.hash === "#skills") $("skills").open = true;
    if (location.hash === "#library") $("library").open = true;
  }
  window.addEventListener("hashchange", openLinkedPanel);
  openLinkedPanel();
  $("filters").addEventListener("submit", event => event.preventDefault());
  $("filters").addEventListener("input", refresh);
  window.addEventListener("pageshow", refresh);
  window.addEventListener("storage", event => { if (!event.key || event.key === "game_progress" || event.key.startsWith(practicePrefix(game.gameId))) refresh(); });
  refresh();
} else {
  $("summary").textContent = "课程目录读取失败。请检查游戏构建结果并刷新。";
}
