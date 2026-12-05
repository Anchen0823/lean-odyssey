async (page) => {
  const root = page.url().match(/^https?:\/\/[^/]+\/g\/[^/]+\/[^/?#]+/)[0];
  const context = await page.context().browser().newContext({ locale: "en-US" });
  const student = await context.newPage();
  const fresh = await page.context().browser().newContext({ locale: "en-US" });

  async function submit(tactic, tab = student) {
    const input = tab.getByRole("textbox", { name: /Enter a tactic|输入策略/ });
    await input.fill(tactic);
    const checked = tab.waitForResponse(response => {
      if (!response.url().endsWith("/check") || response.request().method() !== "POST") return false;
      return response.request().postDataJSON()?.tactics?.at(-1) === tactic;
    }, { timeout: 120000 });
    await input.press("Enter");
    const result = await (await checked).json();
    if (!Array.isArray(result.steps)) throw new Error("Missing Lean response: " + JSON.stringify(result));
    return result;
  }

  try {
    await student.goto(root);
    await student.getByRole("button", { name: "Open menu" }).click();
    await student.getByRole("button", { name: "Upload", exact: true }).click();
    await student.getByLabel("Progress file").setInputFiles("tests/fixtures/workshop-prerequisites.json");
    await student.getByRole("button", { name: /Load selected file/ }).click();
    await student.getByRole("link", { name: "课程复习" }).click();
    await student.getByLabel("练习方式").selectOption("底层");
    await student.getByRole("link", { name: /底层练习/ }).click();
    await student.getByText(/先用 sub_nonneg/).first().waitFor({ timeout: 120000 });
    const forbidden = await submit("nlinarith [sq_nonneg (a - b)]");
    if (forbidden.completed || !JSON.stringify(forbidden.steps).includes("disabled")) {
      throw new Error("Unexpected check of restricted tactic: " + JSON.stringify(forbidden));
    }
    await student.getByText(/is disabled in this level/).first().waitFor();
    await submit("apply sub_nonneg.mp");
    await submit("have he : a ^ 2 + b ^ 2 - 2 * a * b = (a - b) ^ 2 := by ring");
    await submit("rw [he]");
    if (!(await submit("exact sq_nonneg (a - b)")).completed) throw new Error("Manual proof failed");
    await student.goto(root + "/modes/2");
    await student.getByText(/能从哪个平方的非负性得到需要的关系/).first().waitFor({ timeout: 120000 });
    if (!(await submit("nlinarith [sq_nonneg (a - b)]")).completed) throw new Error("Engineering proof failed");
    await student.goto(root + "/modes/3");
    await student.getByRole("button", { name: /Active Goal|当前目标/ }).first().waitFor({ timeout: 120000 });
    if (await student.getByRole("button", { name: /Next hint|下一条提示/ }).count()) throw new Error("Challenge revealed a hint");
    if ((await submit("sorry")).completed) throw new Error("Unfinished proof awarded completion");
    const challenger = await fresh.newPage();
    await challenger.goto(root + "/modes/3");
    await challenger.getByRole("button", { name: /Active Goal|当前目标/ }).first().waitFor({ timeout: 120000 });
    if (!(await submit("nlinarith [sq_nonneg (a - b)]", challenger)).completed) throw new Error("Transfer challenge failed");
    return ["Manual mode rejected direct automation and accepted a structural proof", "Engineering mode accepted the same automation", "Challenge concealed hints and rejected sorry"];
  } finally {
    await fresh.close();
    await context.close();
  }
}
