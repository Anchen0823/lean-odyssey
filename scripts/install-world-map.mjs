import { readFile, writeFile } from "node:fs/promises";
import path from "node:path";

// Keep the pinned client's world layout, progress, and links. Replace only the viewport.
export async function installWorldMap(clientRoot, gameId) {
  const dir = path.join(clientRoot, "src/GamePage");
  const file = path.join(dir, "WorldTree.tsx");
  let source;
  try {
    source = await readFile(file, "utf8");
  } catch (error) {
    if (error.code === "ENOENT") return false; // Static review-only deployment.
    throw error;
  }
  const component = await readFile(new URL("../client/WorldMapViewport.tsx", import.meta.url), "utf8");
  const imported = "import { odysseyGameId, WorldMapViewport } from './WorldMapViewport'";
  const viewport = '<div ref={treeRef} className="h-full overflow-auto">';
  const eol = source.includes("\r\n") ? "\r\n" : "\n";
  let patched = source.replaceAll("\r\n", "\n");
  if (!patched.includes(imported)) {
    const start = "  return (\n    " + viewport;
    const end = "      </svg>\n    </div>";
    if (patched.split(start).length !== 2 || patched.split(end).length !== 2) {
      throw new Error("Unrecognized WorldTree viewport. Check the pinned lean4game client.");
    }
    patched = imported + "\n" + patched.replace(start,
      '  const Viewport = gameId === odysseyGameId ? WorldMapViewport : "div"\n  return (\n    <Viewport ref={treeRef} className="h-full overflow-auto">')
      .replace(end, "      </svg>\n    </Viewport>");
  }
  await writeFile(path.join(dir, "WorldMapViewport.tsx"),
    component + "\nexport const odysseyGameId = " + JSON.stringify(gameId) + "\n");
  const result = patched.replaceAll("\n", eol);
  if (result !== source) await writeFile(file, result);
  return true;
}
