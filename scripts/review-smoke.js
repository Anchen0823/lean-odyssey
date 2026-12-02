async (page) => {
  const root = page.url().match(/^https?:\/\/[^/]+\/g\/[^/]+\/[^/?#]+/)[0];
  const context = await page.context().browser().newContext({ locale: "en-US" });
  const game = await context.newPage();
  const review = await context.newPage();
  const results = [];
  try {
    await game.goto(root);
    const entry = game.getByRole("link", { name: "课程复习" });
    await entry.waitFor();
    await review.goto(await entry.evaluate(link => link.href));
    await review.getByRole("heading", { name: "课程复习" }).waitFor();
    await review.getByText("已通关 0 关，另有 0 关正在练习。").waitFor();
    const catalogSize = await review.locator("#list li").count();
    if (catalogSize < 50) throw new Error("Missing course entries");

    await game.goto(root + "/logic/1");
    const input = game.getByRole("textbox", { name: /Enter a tactic|输入策略/ });
    await game.getByRole("button", { name: /Next hint|下一条提示/ }).click({ timeout: 120000 });
    await input.fill("intro reviewHyp");
    await input.press("Enter");
    await game.getByRole("button", { name: "reviewHyp", exact: true }).last().waitFor();
    await review.getByLabel("学习状态").selectOption("unfinished");
    await review.getByRole("link", { name: /把假设交还给目标/ }).waitFor();
    await review.getByText("练习中 · 看过提示").waitFor();
    results.push("Live unfinished proof and revealed hint shown across tabs");

    await input.fill("exact reviewHyp");
    await input.press("Enter");
    await game.getByText(/Level completed!|关卡完成！/).waitFor({ timeout: 120000 });
    await review.getByText("已通关 1 关，另有 0 关正在练习。").waitFor();
    await review.getByLabel("学习状态").selectOption("hinted");
    await review.getByText("已通关 · 看过提示").waitFor();
    await review.reload();
    await review.getByLabel("学习状态").selectOption("done");
    await review.getByRole("link", { name: /把假设交还给目标/ }).waitFor();
    if (await review.locator("#list li").count() !== 1) throw new Error("Completion filter count");
    results.push("Real completed proof survives reload and status filters");

    await review.getByLabel("学习状态").selectOption("all");
    await review.getByLabel("世界", { exact: true }).selectOption("BigOps");
    await review.getByRole("searchbox").fill("奇数");
    const challenge = review.getByRole("link", { name: /前 n 个奇数的和/ });
    await challenge.waitFor();
    await review.setViewportSize({ width: 390, height: 844 });
    if (await review.evaluate(() => document.documentElement.scrollWidth > window.innerWidth)) {
      throw new Error("Horizontal overflow on mobile");
    }
    await challenge.focus();
    await review.keyboard.press("Enter");
    await review.waitForURL("**/bigops/8");
    results.push("World and text filters, mobile width, keyboard launch");
    return results;
  } catch (error) {
    throw new Error([error.message, ...results, await review.locator("main").innerText({ timeout: 3000 }).catch(() => ""), await game.locator("main").innerText({ timeout: 3000 }).catch(() => "")].join("\n"));
  } finally {
    await context.close();
  }
}
