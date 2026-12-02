import { copyFile, mkdir, readFile, rename, writeFile } from "node:fs/promises";
import path from "node:path";
import { fileURLToPath } from "node:url";

const root = fileURLToPath(new URL("../", import.meta.url));
const publicDir = process.argv[2];
if (!publicDir) throw new Error("Usage: node scripts/install-review.mjs <client-public-dir> [local-folder-name]");
const folder = process.argv[3] || path.basename(path.resolve(root));
if (!folder || /[/\\?#]/.test(folder)) throw new Error("Expected a local game folder name.");
const dest = path.resolve(publicDir, "odyssey-review");
const read = relative => readFile(path.join(root, relative), "utf8");
const data = JSON.parse(await read(".lake/gamedata/game.json"));
const [header, ...lines] = (await read("curriculum/levels.tsv")).trim().split(/\r?\n/);
const fields = header.split("\t");
const worlds = {};
const levels = lines.map(line => {
  const cells = line.split("\t");
  const row = Object.fromEntries(fields.map((key, i) => [key, cells[i]]));
  const world = data.worlds.nodes[row.world];
  const number = Number(row.level);
  const entry = world?.levels[number - 1];
  if (!entry) throw new Error(`Missing compiled level: ${row.id}`);
  worlds[row.world] = world.title;
  return {
    id: row.id, mode: row.mode, world: row.world, worldTitle: world.title, number,
    prerequisites: row.prerequisites.split(/\s+/).filter(Boolean),
    title: entry.title, statement: entry.statement, objective: row.objective,
  };
});
if (levels.length !== Object.values(data.worldSize).reduce((a, b) => a + b, 0)) {
  throw new Error("Rebuild the game and synchronize its catalog before installing the review page.");
}
await mkdir(dest, { recursive: true });
for (const filename of ["index.html", "review.js", "review.css"]) {
  await copyFile(path.join(root, "review", filename), path.join(dest, filename));
}
const gameId = "g/local/" + folder.toLowerCase();
const temporary = path.join(dest, `course.${process.pid}.tmp`);
await writeFile(temporary, JSON.stringify({ gameId, worlds, edges: data.worlds.edges, levels }), "utf8");
await rename(temporary, path.join(dest, "course.json"));
console.log(`Installed review page for ${levels.length} levels at /odyssey-review/index.html`);
