async page => {
  const root = page.url().match(/^https?:\/\/[^/]+\/g\/[^/]+\/[^/?#]+/)[0];
  const context = await page.context().browser().newContext({ viewport: { width: 1200, height: 850 } });
  const tab = await context.newPage();
  try {
    await tab.goto(root + "/logic/2?lang=zh");
    const input = tab.getByRole("textbox", { name: "输入策略" });
    const label = tab.getByText("目标:", { exact: true }).last();
    await label.waitFor({ timeout: 120000 });
    const objectP = await tab.getByRole("button", { name: "P", exact: true }).last().boundingBox();
    const objectQ = await tab.getByRole("button", { name: "Q", exact: true }).last().boundingBox();
    if (!objectP || !objectQ || Math.abs(objectP.y - objectQ.y) < 5) {
      throw new Error("P and Q should appear on separate hypothesis rows");
    }
    async function submit(tactic) {
      await input.fill(tactic);
      await input.press("Enter");
    }
    await submit("intro pair");
    await tab.getByRole("button", { name: "pair", exact: true }).last().waitFor();
    await submit("constructor");
    const second = tab.getByRole("button", { name: "目标 2", exact: true }).last();
    await second.waitFor();
    const goalText = () => label.evaluate(node => node.parentElement.textContent.trim());
    if (!/Q$/.test(await goalText())) throw new Error("Expected Q in the active goal");
    await second.focus();
    await tab.keyboard.press("Enter");
    if (!/P$/.test(await goalText())) throw new Error("Expected P in the second goal");
    await tab.getByRole("button", { name: "当前目标", exact: true }).last().click();
    await submit("exact pair.2");
    await tab.getByText(/中间目标已解决/).last().waitFor();
    await submit("exact pair.1");
    await tab.getByText(/关卡完成！/).waitFor({ timeout: 120000 });
    return ["Chinese goal label and separate object rows", "Inspected two subgoals by keyboard and completed the proof"];
  } catch (error) {
    throw new Error([error.message, await tab.locator("main").innerText()].join("\n"));
  } finally {
    await context.close();
  }
}
