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
    await review.locator("#library summary").click();
    const query = review.getByLabel("查找课程定理");
    for (const topic of ["数列极限", "极限与级数"]) {
      await query.fill(topic + " dist");
      await review.locator("#theorem-results").getByText("Real.dist_eq", { exact: true }).waitFor();
    }
    await query.fill("Nat.gcd_rec");
    const card = review.locator("#theorem-results li");
    await card.getByText("Nat.gcd_rec", { exact: true }).waitFor();
    if (!(await card.locator("code").innerText()).includes("n % m")) throw new Error("Wrong pinned gcd signature");
    const docs = await card.getByRole("link", { name: "Mathlib 在线文档" }).getAttribute("href");
    if (!docs?.includes("pattern=Nat.gcd_rec")) throw new Error("Missing Mathlib declaration link");
    const lesson = card.getByRole("button", { name: /第 4 关/ });
    await lesson.focus();
    await review.keyboard.press("Enter");
    if (await review.getByLabel("选择技能关卡").inputValue() !== "gcd.remainder") throw new Error("Wrong teaching level");
    await review.locator("#skill-status").filter({ hasText: "尚未解锁" }).waitFor();
    await query.fill("no_matching_mathlib_declaration");
    await review.getByText(/没有匹配的定理/).waitFor();
    await review.locator("#library summary").click();
    results.push("Chinese and Lean theorem searches, compiled signature, documented teaching level and empty search");

    const skill = review.getByLabel("选择技能关卡");
    await skill.selectOption("logic.and.swap");
    await review.getByText(/尚未解锁.*本世界第 1 关/).waitFor();
    if (await review.getByRole("link", { name: "进入所选关卡" }).isVisible()) throw new Error("Locked skill linked");
    await review.locator("#parents").getByRole("button", { name: /把假设交还给目标/ }).click();
    await review.getByText("可从本关开始。").waitFor();
    await review.locator("#children").getByRole("button", { name: /交换两个条件/ }).click();
    if (await skill.inputValue() !== "logic.and.swap") throw new Error("Skill branch navigation");
    results.push("Inspected both directions of a locked skill's dependency graph");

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

    await review.getByText(/可开始.*1 \/ 1/).waitFor();
    if (!(await review.getByRole("link", { name: "学习下一关" }).getAttribute("href")).endsWith("/logic/2")) {
      throw new Error("Expected newly unlocked Logic 2");
    }
    await review.locator("#skills summary").click();
    await review.getByLabel("学习状态").selectOption("hinted");
    await review.getByText("已通关 · 看过提示").waitFor();
    await review.reload();
    await review.getByLabel("学习状态").selectOption("done");
    await review.getByRole("link", { name: /把假设交还给目标/ }).waitFor();
    if (await review.locator("#list li").count() !== 1) throw new Error("Completion filter count");
    results.push("Real completed proof survives reload and status filters");

    await review.getByLabel("学习状态").selectOption("all");
    await review.getByLabel("世界", { exact: true }).selectOption("BigOps");
    await review.getByLabel("查找关卡").fill("奇数");
    const challenge = review.getByRole("link", { name: /前 n 个奇数的和/ });

    if (await challenge.count()) throw new Error("Regular mode linked a locked final challenge");
    await game.goto(root);
    await game.getByRole("button", { name: "Game Rules" }).click();
    await game.getByRole("button", { name: "relaxed", exact: true }).click();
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
