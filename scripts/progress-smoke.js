async (page) => {
  const root = page.url().match(/^https?:\/\/[^/]+\/g\/[^/]+\/[^/?#]+/)[0];
  const browser = page.context().browser();
  const first = await browser.newContext({ locale: "en-US" });
  const fresh = await browser.newContext({ locale: "en-US" });
  const results = [];

  async function openUpload(tab) {
    await tab.getByRole("button", { name: "Open menu" }).click();
    await tab.getByRole("button", { name: "Upload", exact: true }).click();
  }

  async function inspect(tab) {
    const entry = tab.getByRole("link", { name: "课程复习" });
    await entry.waitFor();
    const review = await tab.context().newPage();
    await review.goto(await entry.evaluate(link => link.href));
    await review.getByText("已通关 1 关，另有 1 关正在练习。").waitFor();
    await review.getByLabel("学习状态").selectOption("hinted");
    await review.getByRole("link", { name: /把假设交还给目标/ }).waitFor();
    await review.locator("#version summary").click();
    await review.locator("#release-info").getByText(/0\.4\.0（250 关）/).waitFor();
    const version = await review.evaluate(async () => {
      const catalog = await fetch("/odyssey-review/course.json");
      if (!catalog.ok) throw new Error("Could not read the installed curriculum");
      return (await catalog.json()).version;
    });
    await review.locator("#release-info").getByText("当前课程 " + version.courseVersion, { exact: false }).waitFor();
    await review.locator("#release-info").getByText(/1\.0\.0（520 关）/).waitFor();
    await review.close();
  }

  try {
    const source = await first.newPage();
    await source.goto(root);
    await openUpload(source);
    await source.getByLabel("Progress file").setInputFiles("tests/fixtures/legacy-progress.json");
    await source.getByRole("button", { name: /Load selected file/ }).click();
    await inspect(source);
    results.push("Legacy code, completion and revealed hints recognized");

    await source.getByRole("button", { name: "Open menu" }).click();
    const pending = source.waitForEvent("download");
    await source.getByRole("button", { name: "Download", exact: true }).click();
    const download = await pending;
    if (await download.failure()) throw new Error("Export failed");
    // Playwright assigns a temporary file to this isolated browser context.
    const backup = await download.path();
    const target = await fresh.newPage();
    await target.goto(root);
    await openUpload(target);
    await target.getByLabel("Progress file").setInputFiles(backup);
    await target.getByRole("button", { name: /Load selected file/ }).click();
    await inspect(target);
    await target.goto(root + "/logic/2");
    await target.getByRole("button", { name: "h", exact: true }).first().waitFor({ timeout: 120000 });
    const saved = await target.evaluate(() => {
      const all = JSON.parse(localStorage.getItem("game_progress"));
      const game = all.games[location.pathname.split("/").slice(1, 4).join("/")];
      return game.data.Logic[2].proof;
    });
    if (JSON.stringify(saved) !== JSON.stringify(["intro h", "constructor"])) {
      throw new Error("Restored proof differs: " + JSON.stringify(saved));
    }
    results.push("Real JSON export restored in a clean session, including unfinished proof steps");

    const review = await fresh.newPage();
    await review.goto(root.split("/g/")[0] + "/odyssey-review/index.html");
    await review.getByText("已通关 1 关，另有 1 关正在练习。").waitFor();
    async function erase(action) {
      await target.getByRole("button", { name: "Open menu" }).click();
      await target.getByRole("button", { name: "Erase", exact: true }).click();
      await target.getByRole("button", { name: action, exact: true }).click();
    }
    await erase("Cancel");
    await target.getByRole("button", { name: "h", exact: true }).first().waitFor();
    await erase("Delete this Level");
    await review.getByText("已通关 1 关，另有 0 关正在练习。").waitFor();
    await target.goto(root);
    await erase("Delete Everything");
    await review.getByText("已通关 0 关，另有 0 关正在练习。").waitFor();
    await openUpload(target);
    await target.getByLabel("Progress file").setInputFiles(backup);
    await target.getByRole("button", { name: /Load selected file/ }).click();
    await review.getByText("已通关 1 关，另有 1 关正在练习。").waitFor();
    results.push("Cancelled reset, cleared one level, cleared game and restored the backup");
    return results;
  } finally {
    await fresh.close();
    await first.close();
  }
}
