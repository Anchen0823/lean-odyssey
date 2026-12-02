async (page) => {
  const match = page.url().match(/^https?:\/\/[^/]+\/g\/[^/]+\/[^/?#]+/);
  if (!match) throw new Error("Open the game's overview before running this check.");
  const root = match[0];
  const context = await page.context().browser().newContext({ locale: "en-US" });
  const student = await context.newPage();
  const input = student.getByRole("textbox", { name: /Enter a tactic|输入策略/ });
  const completed = student.getByText(/Level completed!|关卡完成！/);
  const next = student.getByRole("link", { name: /Next level|下一关/ });
  const results = [];

  async function open(world, level) {
    await student.goto(root + "/" + world + "/" + level);
    await input.waitFor({ timeout: 120000 });
    await student.getByRole("button", { name: /Active Goal|当前目标/ }).last().waitFor({ timeout: 120000 });
  }

  async function submit(tactic) {
    await input.fill(tactic);
    const checked = student.waitForResponse(response =>
      response.url().endsWith("/check") && response.request().method() === "POST" &&
      response.request().postDataJSON()?.tactics?.at(-1) === tactic, { timeout: 120000 });
    await input.press("Enter");
    const result = await checked;
    if (!result.ok()) throw new Error("Lean check failed (" + result.status() + "): " + await result.text());
  }

  try {
    await open("logic", 1);
    await student.getByText("把假设交还给目标", { exact: false }).first().waitFor();
    await submit("exact odysseyUnknown");
    await student.getByText(/Unknown identifier/i).first().waitFor({ timeout: 120000 });
    if (await completed.isVisible()) throw new Error("Invalid proof awarded completion");
    results.push("L01 unknown identifier rejected");

    await submit("intro learner");
    await student.getByRole("button", { name: "learner", exact: true }).last().waitFor();
    if (await completed.isVisible()) throw new Error("Incomplete proof awarded completion");
    results.push("L01 introduced hypothesis visible in unfinished proof");

    await submit("exact learner");
    await completed.waitFor({ timeout: 120000 });
    await student.reload();
    await completed.waitFor({ timeout: 120000 });
    await next.click();
    await student.waitForURL("**/logic/2");
    results.push("L01 completed, persisted after refresh and navigated to L02");

    await open("algebra", 1);
    await submit("exact sq_nonneg _");
    await completed.waitFor({ timeout: 120000 });
    results.push("A01 alternate square proof completed");

    await open("finset", 4);
    await submit("intro hx");
    await student.getByRole("button", { name: "hx", exact: true }).last().waitFor();
    await submit("exact (Finset.mem_erase.mp hx).1 rfl");
    await completed.waitFor({ timeout: 120000 });
    results.push("S04 erase proof completed with renamed hypothesis");

    await open("natural", 3);
    await submit("induction n with | zero => rfl | succ k ih => exact congrArg Nat.succ ih");
    await completed.waitFor({ timeout: 120000 });
    results.push("N03 induction on zero and successor completed");

    await open("sets", 2);
    await submit("exact ⟨hs, ht⟩");
    await completed.waitFor({ timeout: 120000 });
    results.push("Intersection membership completed");

    await open("functions", 7);
    await submit("exact fun y => ⟨g y, h y⟩");
    await completed.waitFor({ timeout: 120000 });
    results.push("Right inverse supplied a surjectivity witness");

    await open("bigops", 8);
    await submit("induction n with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring");
    await completed.waitFor({ timeout: 120000 });
    results.push("Sum of odd numbers completed by induction");
    await open("quantifiers", 3);
    await submit("intro he hall; rcases he with ⟨x, hn⟩; exact hn (hall x)");
    await completed.waitFor({ timeout: 120000 });
    results.push("A concrete counterexample refuted a universal claim");
    await open("setmaps", 4);
    await submit("exact ⟨x, hx, rfl⟩");
    await completed.waitFor({ timeout: 120000 });
    results.push("Image membership accepted an explicit input witness");
    await open("distance", 7);
    await submit("exact le_trans (abs_sub_le x y z) (add_le_add hxy hyz)");
    await completed.waitFor({ timeout: 120000 });
    results.push("A waypoint bound combined two measured distances");
    await open("invariants", 4);
    await submit("induction n with | zero => exact ⟨hp, hq⟩ | succ k ih => exact ⟨sp k ih.2, sq k ih.1⟩");
    await completed.waitFor({ timeout: 120000 });
    results.push("Coupled induction maintained both hypotheses");
    await open("divisibility", 1);
    await submit("exact ⟨k, rfl⟩");
    await completed.waitFor({ timeout: 120000 });
    results.push("An integer quotient witnessed divisibility");
    await open("relations", 8);
    await submit("intro claim; have bad := claim 0 2 rfl; omega");
    await completed.waitFor({ timeout: 120000 });
    results.push("A counterexample separated congruence from equality");
    await open("linearmaps", 8);
    await submit("change p.1 + p.2 = 0 ↔ p.1 = -p.2");
    await submit("exact add_eq_zero_iff_eq_neg");
    await completed.waitFor({ timeout: 120000 });
    results.push("Identified the kernel of the coordinate-sum linear map");
    return results;
  } catch (error) {
    throw new Error([student.url(), ...results, await student.locator("main").innerText(), error.message].join("\n"));
  } finally {
    await context.close();
  }
}
