import { readFile, writeFile } from "node:fs/promises";
import path from "node:path";

// The pinned client distinguishes a new checked submission from reloading a
// saved error. Hook that distinction so incomplete proofs produce no mistake.
export async function installPracticeHook(clientRoot, gameId) {
  const file = path.join(clientRoot, "src/Masks/Typewriter/typewriter-atoms.ts");
  let source;
  try {
    source = await readFile(file, "utf8");
  } catch (error) {
    if (error.code === "ENOENT") return false;
    throw error;
  }
  const original = source;
  const eol = source.includes("\r\n") ? "\r\n" : "\n";
  source = source.replaceAll("\r\n", "\n");
  const oldImport = "import { levelIdAtom, worldIdAtom } from '../../state/location-atoms'";
  const newImport = "import { gameIdAtom, levelIdAtom, worldIdAtom } from '../../state/location-atoms'";
  const marker = "  const submittedFrom = get.peek(submittedFromAtom)\n";
  const start = "  // Lean Odyssey practice: begin\n";
  const end = "  // Lean Odyssey practice: end\n";
  const startIndex = source.indexOf(start);
  const endIndex = source.indexOf(end);
  if ((startIndex >= 0) !== (endIndex >= 0)) throw new Error("Incomplete practice hook in " + file);
  if (startIndex >= 0) source = source.slice(0, startIndex) + source.slice(endIndex + end.length);
  if ((!source.includes(oldImport) && !source.includes(newImport)) || source.split(marker).length !== 2) {
    throw new Error("Unrecognized proof submission handler; verify the pinned lean4game revision.");
  }
  const hook = [
    "  if (submittedFrom && failed && get.peek(gameIdAtom) === " + JSON.stringify(gameId) + ") {",
    "    const world = get.peek(worldIdAtom)?.toLowerCase()",
    "    const level = get.peek(levelIdAtom)",
    "    if (world && level) {",
    "      try {",
    "        const key = " + JSON.stringify("odyssey-practice:v1:" + gameId + ":") + " + world + ':' + level + ':error'",
    "        localStorage.setItem(key, String(Date.now()))",
    "      } catch { /* The game also works without writable browser storage. */ }",
    "    }",
    "  }",
  ].join("\n") + "\n";
  const result = source.replace(oldImport, newImport).replace(marker, marker + start + hook + end).replaceAll("\n", eol);
  if (result !== original) await writeFile(file, result);
  return true;
}
