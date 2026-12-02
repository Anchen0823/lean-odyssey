import assert from "node:assert/strict";
import { practiceKey, practiceQueue } from "../review/practice.mjs";

const values = new Map();
const storage = { getItem: key => values.get(key) ?? null };
const now = Date.UTC(2026, 11, 3);
const day = 86400000;
const gameId = "g/local/odyssey";
const base = { world: "Logic", done: false, locked: "", hinted: false, state: "new", prerequisites: [] };
const levels = [
  { ...base, number: 1, id: "assumption", done: true, state: "done" },
  { ...base, number: 2, id: "swap", done: true, state: "done", hinted: true },
  { ...base, number: 3, id: "compose", state: "unfinished" },
  { ...base, world: "Algebra", number: 1, id: "square" },
  { ...base, world: "Algebra", number: 2, id: "strict", locked: "square" },
  { ...base, number: 4, id: "later", prerequisites: ["compose"] },
];
const recommend = (world = "") => practiceQueue(levels, { storage, gameId, now, world }).map(x => x.level.id);
assert.deepEqual(recommend(), ["compose", "swap", "square"]);
values.set(practiceKey(gameId, levels[0], "error"), String(now - day));
values.set(practiceKey(gameId, levels[4], "error"), String(now - day));
assert.deepEqual(recommend(), ["assumption", "compose", "swap"]);
assert.deepEqual(recommend("Algebra"), ["square"]);
values.set(practiceKey(gameId, levels[0], "reviewed"), String(now - day / 2));
assert.deepEqual(recommend(), ["compose", "swap", "square"]);
values.set(practiceKey(gameId, levels[0], "error"), String(now - 1000));
assert.equal(recommend()[0], "assumption");
values.set(practiceKey(gameId, levels[0], "error"), "broken");
values.set(practiceKey(gameId, levels[0], "reviewed"), String(now - 7 * day));
assert.deepEqual(recommend(), ["compose", "swap", "assumption"]);
assert.equal(practiceQueue(levels, { storage: null, gameId, now })[0].level.id, "compose");
console.log("Practice queue checked with a fixed clock, two worlds, locked skills and corrupt records.");
