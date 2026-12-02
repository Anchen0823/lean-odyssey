async (page) => {
  const root = page.url().match(/^https?:\/\/[^/]+\/g\/[^/]+\/[^/?#]+/)?.[0];
  if (!root) throw new Error("Open the game overview first.");
  const context = await page.context().browser().newContext({ locale: "en-US" });
  const student = await context.newPage();
  const review = await context.newPage();
  const results = [];
  try {
    await review.goto(root.split("/g/")[0] + "/odyssey-review/index.html#practice");
    const scope = review.getByLabel("复习范围");
    await scope.selectOption("Expectation");
    await review.getByText("这个范围内暂无可复习的已解锁关卡。").waitFor();
    await scope.selectOption("Logic");
    await review.reload();
    await scope.waitFor();
    if (await scope.inputValue() !== "Logic") throw new Error("Practice focus did not survive reload.");
    const list = review.locator("#practice-list");
    const title = "把假设交还给目标";
    const item = list.getByRole("listitem").filter({ hasText: title });
    await item.getByRole("link").waitFor();
    results.push("Saved the study focus and excluded locked worlds");

    await student.goto(root + "/logic/1");
    const input = student.getByRole("textbox", { name: /Enter a tactic|输入策略/ });
    await student.getByRole("button", { name: /Active Goal|当前目标/ }).last().waitFor({ timeout: 120000 });
    async function submit(tactic, expectError) {
      await input.fill(tactic);
      const checked = student.waitForResponse(response => response.url().endsWith("/check") &&
        response.request().method() === "POST" && response.request().postDataJSON()?.tactics?.at(-1) === tactic);
      await input.press("Enter");
      const response = await checked;
      const proof = await response.json();
      const last = proof.steps.at(-1);
      if (!response.ok() || last.tactic !== tactic || last.diagnostics.some(d => d.severity === 1) !== expectError) {
        throw new Error("Unexpected Lean check for " + tactic);
      }
    }
    await submit("intro practiceHyp", false);
    await item.getByText(/未完成的证明/).waitFor();
    await submit("exact unknownPracticeExample", true);
    await item.getByText(/报错记录/).waitFor();
    const key = await review.evaluate(() => Object.keys(localStorage).find(k => k.startsWith("odyssey-practice:") && k.endsWith(":logic:1:error")));
    if (!key) throw new Error("Missing mistake date.");
    const before = await review.evaluate(k => localStorage.getItem(k), key);
    if (!/^\d+$/.test(before)) throw new Error("Expected only a date for this level.");
    await student.reload();
    await student.getByText(/Unknown identifier/i).first().waitFor({ timeout: 120000 });
    if (await review.evaluate(k => localStorage.getItem(k), key) !== before) throw new Error("Reopening a saved error changed its date.");
    results.push("Distinguished a genuine Lean error from unfinished input and from a reload");

    await submit("exact practiceHyp", false);
    await student.getByText(/Level completed!|关卡完成！/).waitFor({ timeout: 120000 });
    await item.getByRole("button", { name: /标记已复习/ }).click();
    await review.getByText(/已记录.*七天后/).waitFor();
    await review.reload();
    await scope.waitFor();
    await list.getByRole("link").first().waitFor();
    if (await item.count()) throw new Error("Reviewed item was immediately recommended again.");
    results.push("A completed problem with an error could be reviewed and deferred for seven days");
    return results;
  } finally { await context.close(); }
}
