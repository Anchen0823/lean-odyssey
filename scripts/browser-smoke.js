async (page) => {
  const match = page.url().match(/^https?:\/\/[^/]+\/g\/[^/]+\/[^/?#]+/);
  if (!match) throw new Error("Open the game's overview before running this check.");
  const root = match[0];
  const context = await page.context().browser().newContext({ locale: "en-US" });
  const student = await context.newPage();
  const input = student.getByRole("textbox", { name: /Enter a tactic|输入策略/ });
  const completed = student.getByText(/Level completed!|关卡完成！/);
  const next = student.locator("main").getByRole("link", { name: /Next level|下一关/ });
  const results = [];

  async function open(world, level) {
    await student.goto(root + "/" + world + "/" + level);
    await input.waitFor({ timeout: 120000 });
    await student.getByRole("button", { name: /Active Goal|当前目标/ }).last().waitFor({ timeout: 120000 });
  }

  async function submit(tactic, { expectError = false } = {}) {
    await input.fill(tactic);
    const checked = student.waitForResponse(response =>
      response.url().endsWith("/check") && response.request().method() === "POST" &&
      response.request().postDataJSON()?.tactics?.at(-1) === tactic, { timeout: 120000 });
    await input.press("Enter");
    const result = await checked;
    if (!result.ok()) throw new Error("Lean check failed (" + result.status() + "): " + await result.text());
    const proof = await result.json();
    const step = proof.steps.at(-1);
    if (step?.tactic !== tactic) throw new Error("Missing checked step: " + tactic);
    const errors = step.diagnostics.filter(diagnostic => diagnostic.severity === 1);
    if (Boolean(errors.length) !== expectError) {
      throw new Error([tactic, ...errors.map(error => error.message)].join("\n"));
    }
    if (!expectError) await student.getByText(tactic, { exact: true }).first().waitFor();
  }

  try {
    await open("logic", 1);
    await student.getByText("把假设交还给目标", { exact: false }).first().waitFor();
    await submit("exact odysseyUnknown", { expectError: true });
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

    await open("logic", 2);
    await submit("intro pair");
    await submit("constructor");
    await student.getByText("pair.2", { exact: true }).first().waitFor();
    await submit("exact pair.2");
    await submit("exact pair.1");
    await completed.waitFor();
    results.push("L02 taught projections at the first subgoal using the student's pair name");

    await open("logic", 4);
    await submit("constructor");
    await submit("intro either");
    await submit("rcases either with evidence | answer");
    await student.getByText(/这一支同时假设 P 成立和 P 不成立/).first().waitFor();
    await submit("exfalso");
    await student.getByText("hn evidence", { exact: true }).first().waitFor();
    if (await completed.isVisible()) throw new Error("Switching to False completed the proof");
    await submit("exact evidence", { expectError: true });
    await submit("exact hn evidence");
    await submit("exact answer");
    await submit("intro answer");
    await submit("right");
    await submit("exact answer");
    await completed.waitFor({ timeout: 120000 });
    results.push("L04 taught contradiction at the active branch using the student's hypothesis name");

    await open("algebra", 1);
    await submit("exact sq_nonneg _");
    await completed.waitFor({ timeout: 120000 });
    results.push("A01 alternate square proof completed");

    await open("algebra", 3);
    await submit("have bound := sq_nonneg (a - b)");
    await student.getByText("nlinarith [bound]", { exact: true }).first().waitFor();
    await submit("nlinarith [bound]");
    await completed.waitFor();
    results.push("A03 connected the named intermediate inequality to its next command");

    await open("finset", 2);
    const syntaxLink = student.getByRole("link", { name: "写法速查" }).first();
    const guide = await context.newPage();
    try {
      await guide.goto(await syntaxLink.evaluate(link => link.href));
      await guide.locator(":target").getByRole("heading", { name: ".mp 和 .mpr 往哪边走？" }).waitFor();
    } finally {
      await guide.close();
    }
    await submit("exact Or.inr hb", { expectError: true });
    await submit("apply Finset.mem_insert.mpr");
    await student.getByText(/假设 hb 证明的是右边那项/).first().waitFor();
    await submit("right");
    await submit("exact hb");
    await completed.waitFor();
    results.push("S02 linked to the iff example and accepted evidence in the taught direction");

    await open("finset", 4);
    await submit("intro hx");
    await student.getByRole("button", { name: "hx", exact: true }).last().waitFor();
    await submit("exact (Finset.mem_erase.mp hx).1", { expectError: true });
    await submit("rcases Finset.mem_erase.mp hx with ⟨different, member⟩");
    await student.getByText(/different 的类型是 a ≠ a/).first().waitFor();
    if (await completed.isVisible()) throw new Error("Naming the contradiction finished the proof");
    await submit("exact different rfl");
    await completed.waitFor({ timeout: 120000 });
    results.push("S04 distinguished self-inequality from False and applied it to reflexivity");

    await open("natural", 3);
    const review = student.getByRole("link", { name: "零次迭代" }).first();
    if (!(await review.evaluate(link => link.pathname)).endsWith("/natural/2")) throw new Error("Incorrect prerequisite URL");
    await submit("induction n");
    await submit("rfl");
    await submit("rfl", { expectError: true });
    const nextInduction = student.getByText(/^exact congrArg Nat\.succ \S+$/).first();
    const command = await nextInduction.innerText();
    await submit(command.trim());
    await completed.waitFor();
    results.push("N03 showed and accepted the successor command with Lean's actual induction hypothesis");

    await open("natural", 4);
    await student.getByText(/让 Lean 做这次计算并核对两边/).first().waitFor();
    for (const [tabName, group, entry] of [
      [/^Definitions$|^定义$/, "有限集合与计数", "Disjoint"],
      [/^Theorems$|^定理$/, "逻辑与等式", "congrArg"],
    ]) {
      await student.getByRole("button", { name: tabName }).click();
      await student.getByRole("button", { name: group, exact: true }).click();
      await student.getByRole("button", { name: entry, exact: true }).click();
      const heading = student.getByRole("heading", { name: new RegExp(entry + "$") });
      await heading.waitFor();
      await heading.locator("..").getByRole("button", { name: /Close|关闭/i }).click();
    }
    results.push("Grouped definition and theorem cards retain their documentation");
    await submit("simp [Nat.succ]", { expectError: true });
    await submit("rfl");
    await completed.waitFor();
    results.push("N04 explained automatic reduction and recovered from the learner's failed simplification");

    const examples = [
      {
        world: "sets", level: 2,
        tactics: ["exact ⟨hs, ht⟩"],
        result: "Intersection membership completed",
      },
      {
        world: "functions", level: 7,
        tactics: ["exact fun y => ⟨g y, h y⟩"],
        result: "Right inverse supplied a surjectivity witness",
      },
      {
        world: "bigops", level: 8,
        tactics: ["induction n with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring"],
        result: "Sum of odd numbers completed by induction",
      },
      {
        world: "quantifiers", level: 3,
        tactics: ["intro he hall; rcases he with ⟨x, hn⟩; exact hn (hall x)"],
        result: "A concrete counterexample refuted a universal claim",
      },
      {
        world: "setmaps", level: 4,
        tactics: ["exact ⟨x, hx, rfl⟩"],
        result: "Image membership accepted an explicit input witness",
      },
      {
        world: "distance", level: 7,
        tactics: ["exact le_trans (abs_sub_le x y z) (add_le_add hxy hyz)"],
        result: "A waypoint bound combined two measured distances",
      },
      {
        world: "invariants", level: 4,
        tactics: ["induction n with | zero => exact ⟨hp, hq⟩ | succ k ih => exact ⟨sp k ih.2, sq k ih.1⟩"],
        result: "Coupled induction maintained both hypotheses",
      },
      {
        world: "divisibility", level: 1,
        tactics: ["exact ⟨k, rfl⟩"],
        result: "An integer quotient witnessed divisibility",
      },
      {
        world: "relations", level: 8,
        tactics: ["intro claim; have bad := claim 0 2 rfl; omega"],
        result: "A counterexample separated congruence from equality",
      },
      {
        world: "linearmaps", level: 8,
        tactics: [
          "change p.1 + p.2 = 0 ↔ p.1 = -p.2",
          "exact add_eq_zero_iff_eq_neg",
        ],
        result: "Identified the kernel of the coordinate-sum linear map",
      },
      {
        world: "gcd", level: 4,
        tactics: ["exact Eq.symm (Nat.gcd_rec a b)"],
        result: "A Euclidean remainder step preserved the greatest common divisor",
      },
      {
        world: "counting", level: 8,
        tactics: [
          "intro hf",
          "have bound := Finset.card_le_card inside",
          "rw [Finset.card_image_of_injective s hf] at bound",
          "omega",
        ],
        result: "The pigeonhole principle ruled out an injective function",
      },
      {
        world: "limits", level: 4,
        tactics: [
          "apply Metric.tendsto_atTop.mpr",
          "intro ε he",
          "obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu ε he",
          "exact ⟨N, fun n hn => hN (n + 1) (by omega)⟩",
        ],
        result: "An explicit threshold proved convergence of the shifted sequence",
      },
      {
        world: "groupmaps", level: 8,
        tactics: [
          "intro x y hxy",
          "have member : x / y ∈ f.ker := f.div_mem_ker_iff.mpr hxy",
          "exact div_eq_one.mp (hker _ member)",
        ],
        result: "The trivial kernel forced equal inputs from equal images",
      },
      {
        world: "groupmaps", level: 9,
        tactics: ["rcases p with ⟨x, y⟩", "change x = 1 ↔ ∃ h : H, (x, y) = (1, h)", "simp"],
        result: "Computed the kernel of the first projection in a product group",
      },
      {
        world: "congruences", level: 8,
        tactics: [
          "let witness := Nat.chineseRemainder' ok",
          "exact ⟨witness.val, witness.property⟩",
        ],
        result: "Constructed one number satisfying two compatible residue conditions",
      },
      {
        world: "matrices", level: 4,
        tactics: ["rw [Matrix.mul_apply]", "rw [Fin.sum_univ_two]"],
        result: "Expanded the upper-right entry of a matrix product into two scalar terms",
      },
      {
        world: "matrices", level: 8,
        tactics: ["change (A * B) *ᵥ v = A *ᵥ (B *ᵥ v)", "exact Eq.symm (Matrix.mulVec_mulVec v A B)"],
        result: "Verified the order of composition for matrix linear maps",
      },
      {
        world: "binomial", level: 9,
        tactics: [
          "simp only [Finset.card_powersetCard, Finset.card_insert_of_notMem hx]",
          "exact Nat.choose_succ_succ' s.card k",
        ],
        result: "Counted a fixed-size subset layer before and after inserting a fresh element",
      },
      {
        world: "continuity", level: 6,
        tactics: [
          "apply Metric.continuousAt_iff.mpr",
          "intro ε he",
          "obtain ⟨budget, hb, outer⟩ := Metric.continuousAt_iff.mp hg ε he",
          "obtain ⟨δ, hd, inner⟩ := Metric.continuousAt_iff.mp hf budget hb",
          "exact ⟨δ, hd, fun _ hx => outer (inner hx)⟩",
        ],
        hintAfter: { step: 3, text: /现在外层要求输入距离小于.*budget/ },
        result: "Chose nested radii for function composition and matched the hint to the student's name",
      },
      {
        world: "primefactors", level: 8,
        tactics: [
          "by_contra h",
          "have small : p ≤ n := by omega",
          "have old := Nat.dvd_factorial hp.pos small",
          "exact hp.not_dvd_one ((Nat.dvd_add_iff_right old).mpr hd)",
        ],
        result: "A prime dividing the factorial successor exceeded the proposed bound",
      },
      {
        world: "polynomialroots", level: 9,
        tactics: [
          "obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha",
          "rw [hq] at hb ⊢",
          "have excluded : ¬(X-C a).IsRoot b := fun h => different (Eq.symm (root_X_sub_C.mp h))",
          "exact mul_dvd_mul_left _ (Polynomial.dvd_iff_isRoot.mpr ((Polynomial.root_mul.mp hb).resolve_left excluded))",
        ],
        result: "Two distinct polynomial roots gave a product of two linear factors",
      },
      {
        world: "bases", level: 9,
        tactics: [
          "intro other",
          "obtain ⟨c⟩ := other",
          "have left : Module.finrank K V = n := by simpa using Module.finrank_eq_card_basis b",
          "have right : Module.finrank K V = n+1 := by simpa using Module.finrank_eq_card_basis c",
          "omega",
        ],
        result: "Two finite basis sizes could not differ by one",
      },
      {
        world: "quotientrings", level: 9,
        tactics: [
          "have vanishes : ∀ x ∈ I, Ideal.Quotient.mk J x = 0 := fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ hx)",
          "refine ⟨Ideal.Quotient.lift I (Ideal.Quotient.mk J) vanishes, ?_⟩",
          "intro x",
          "rfl",
        ],
        result: "Constructed a ring homomorphism between quotient rings from ideal inclusion",
      },
      {
        world: "derivatives", level: 6,
        tactics: [
          "have combined := hg.comp a hf",
          "simpa only [Function.comp_def] using combined",
        ],
        result: "Composed the outer derivative at the value of the inner function",
      },
      {
        world: "integrals", level: 9,
        tactics: [
          "have left := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun x _ => hF x) (hf.intervalIntegrable _ _)",
          "have right := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := b) (b := c) (fun x _ => hF x) (hf.intervalIntegrable _ _)",
          "linarith",
        ],
        result: "Recovered the midpoint relation on primitive values from equal integrals",
      },
      {
        world: "finiteevents", level: 9,
        tactics: [
          "have u : P.mass (s ∪ t) ≤ ∑ x, P.weight x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => P.nonneg i)",
          "rw [P.total] at u",
          "have count : P.mass (s ∪ t) + P.mass (s ∩ t) = P.mass s + P.mass t := Finset.sum_union_inter",
          "linarith",
        ],
        result: "Bounded overlap from two marginal probabilities",
      },
      {
        world: "expectation", level: 9,
        tactics: [
          "have inside := Finset.sum_le_sum (s := s) (fun i hi => mul_le_mul_of_nonneg_left (hs i hi) (P.nonneg i))",
          "have outside : (∑ i ∈ s, P.weight i * X i) ≤ P.mean X := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => mul_nonneg (P.nonneg i) (hX i))",
          "rw [mul_comm, FiniteLaw.mass, Finset.sum_mul]",
          "exact le_trans inside outside",
        ],
        result: "Derived the Markov bound by comparing the event sum with the total mean",
      },
      {
        world: "decisions", level: 8,
        tactics: [
          "have impossible (b : B) : False := (hA.mp (hB.mp b).1) b",
          "constructor",
          "exact hA.mpr impossible",
          "constructor",
          "exact impossible",
          "intro c",
          "exact impossible (hB.mpr ⟨hA.mpr impossible,c⟩)",
        ],
        result: "Deduced all three truth values from the two linked claims",
      },
      {
        world: "leastsquares", level: 9,
        tactics: [
          "constructor",
          "intro best",
          "have h := best (P.mean X)",
          "rw [FiniteLaw.squared_loss P X m, FiniteLaw.squared_loss P X (P.mean X)] at h",
          "have zero : (P.mean X-m)^2 = 0 := by nlinarith [sq_nonneg (P.mean X-m)]",
          "exact Eq.symm (sub_eq_zero.mp (sq_eq_zero_iff.mp zero))",
          "rintro rfl t",
          "rw [FiniteLaw.squared_loss P X (P.mean X), FiniteLaw.squared_loss P X t]",
          "nlinarith [sq_nonneg (P.mean X-t)]",
        ],
        result: "Proved that only the mean minimizes the expected squared loss",
      },
      {
        world: "fibonacci", level: 9,
        tactics: [
          "constructor",
          "intro m n h",
          "have g := Nat.fib_gcd m n",
          "rw [h.gcd_eq_one, Nat.fib_one] at g",
          "exact Eq.symm g",
          "exact ⟨2,4,by decide,by decide⟩",
        ],
        result: "Transferred coprimality to Fibonacci numbers and refuted the converse",
      },
      {
        world: "modularpowers", level: 9,
        tactics: [
          "apply (Nat.modEq_and_modEq_iff_modEq_mul hmn).mp",
          "constructor",
          "obtain ⟨q,hq⟩ := Nat.dvd_lcm_left (Nat.totient m) (Nat.totient n)",
          "rw [hq, pow_mul]",
          "simpa using (Nat.ModEq.pow_totient ham).pow q",
          "obtain ⟨q,hq⟩ := Nat.dvd_lcm_right (Nat.totient m) (Nat.totient n)",
          "rw [hq, pow_mul]",
          "simpa using (Nat.ModEq.pow_totient han).pow q",
        ],
        result: "Combined Euler periods for two coprime moduli",
      },
      {
        world: "partitions", level: 9,
        tactics: [
          "refine ⟨Quotient.lift f (fun x y xy => h x y xy),fun _ => rfl,?_⟩",
          "intro g hg",
          "exact funext (fun q => Quotient.inductionOn q (fun x => hg x))",
        ],
        result: "Descended a class-constant function and verified uniqueness on representatives",
      },
      {
        world: "bijections", level: 9,
        tactics: [
          "intro allSets",
          "obtain ⟨a,h⟩ := allSets {x | x ∉ f x}",
          "have contrary : (a ∈ f a) = (a ∉ f a) := congrArg (fun s : Set α => a ∈ s) h",
          "have impossible : a ∉ f a := fun member => (Eq.mp contrary member) member",
          "exact impossible (Eq.mpr contrary impossible)",
        ],
        result: "Used the diagonal set to rule out a surjection onto a powerset",
      },
      {
        world: "conditioning", level: 9,
        tactics: [
          "have joint := OdysseyCondition.product P alarm fault hf",
          "have alternative := OdysseyCondition.product P alarm faultᶜ hc",
          "have total := OdysseyCondition.split P alarm fault",
          "have norm : P.mass faultᶜ + P.mass fault = 1 := Eq.trans (Finset.sum_compl_add_sum fault P.weight) P.total",
          "rw [hit,prior] at joint",
          "rw [falseAlarm] at alternative",
          "apply (div_eq_iff (ne_of_gt ha)).mpr",
          "rw [Finset.inter_comm]",
          "linarith",
        ],
        result: "Computed the posterior probability of a rare fault from the two alarm rates",
      },
      {
        world: "covariance", level: 9,
        tactics: [
          "apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul",
          "intro i _",
          "exact mul_nonneg (P.nonneg i) (sq_nonneg _)",
          "intro i _",
          "exact mul_nonneg (P.nonneg i) (sq_nonneg _)",
          "intro i _",
          "apply le_of_eq",
          "ring",
        ],
        result: "Proved the covariance bound for arbitrary finite laws including zero variance",
      },
      {
        world: "modelcounts", level: 9,
        mistake: "exact ⟨Fintype.equivFinOfCardEq (by simp)⟩",
        partialAfter: 2,
        tactics: [
          "constructor",
          "exact ⟨Fintype.equivFinOfCardEq (by simp)⟩",
          "intro m hm",
          "rintro ⟨f,hf⟩",
          "have bound := Fintype.card_le_of_injective f hf",
          "simp at bound",
          "omega",
        ],
        result: "Constructed an optimal bit encoding and ruled out every smaller alphabet",
      },
      {
        world: "incidence", level: 9,
        mistake: "exact ⟨0, h 0⟩",
        partialAfter: 2,
        tactics: [
          "by_contra none",
          "have upper (b : Fin 9) : degree (fun b a => R a b) b ≤ 4 := by by_contra big; exact none ⟨b,by omega⟩",
          "have count := OdysseyIncidence.capacity R 4 4 h upper",
          "simp at count",
        ],
        result: "Found an overloaded station by combining row demand and column capacity",
      },
      {
        world: "metricgeometry", level: 9,
        tactics: [
          "refine ⟨hf.fixedPoint f, ?_, ?_⟩",
          "constructor",
          "exact hf.fixedPoint_isFixedPt",
          "intro y",
          "exact hf.tendsto_iterate_fixedPoint y",
          "intro x hx",
          "exact hf.fixedPoint_unique hx.1",
        ],
        result: "Built a fixed point, global attraction and uniqueness in a complete metric space",
      },
      {
        world: "series", level: 9,
        tactics: [
          "have tail := OdysseySeries.tail (1/2) (by norm_num) (by norm_num) k",
          "norm_num at tail",
          "constructor",
          "rw [tail]",
          "positivity",
          "rw [Finset.sum_range_succ]",
          "linarith",
        ],
        result: "Derived nonnegative truncation error and its exact halving after one further term",
      },
      {
        world: "determinants", level: 9,
        tactics: [
          "rintro ⟨B,prod⟩",
          "have obstruction := congrArg Matrix.det prod",
          "rw [Matrix.det_mul,Matrix.det_one,h] at obstruction",
          "omega",
        ],
        result: "Excluded an integer right inverse using the determinant and parity",
      },
      {
        world: "ranknullity", level: 9,
        tactics: [
          "rintro ⟨decode,left⟩",
          "obtain ⟨v,nz,hv⟩ := OdysseyRank.invisible f h",
          "apply nz",
          "apply left.injective",
          "rw [hv,map_zero]",
        ],
        result: "Ruled out every decoder of a dimension-reducing linear measurement",
      },
      {
        world: "groupactions", level: 9,
        tactics: [
          "constructor",
          "intro unique a fixed",
          "apply unique",
          "change a • x=(1:G) • x",
          "rw [one_smul]",
          "exact fixed",
          "intro onlyOne a b same",
          "have relative := (OdysseyAction.collision a b x).mp same",
          "exact inv_mul_eq_one.mp (onlyOne _ relative)",
        ],
        result: "Characterized identifiable operations by the stabilizer of the observed state",
      },
      {
        world: "cosetindex", level: 9,
        tactics: [
          "have divides := Subgroup.index_dvd_of_le nest",
          "rw [idx] at divides",
          "rcases (Nat.dvd_prime prime).mp divides with one | same",
          "exact Or.inl (Subgroup.index_eq_one.mp one)",
          "have count := Subgroup.relIndex_mul_index nest",
          "rw [idx,same] at count",
          "have relative : H.relIndex K=1 := (Nat.eq_of_mul_eq_mul_right prime.pos) (by simpa using count)",
          "exact Or.inr (le_antisymm (Subgroup.relIndex_eq_one.mp relative) nest)",
        ],
        result: "Proved that a subgroup of prime index admits no strict intermediate subgroup",
      },
      {
        world: "formulasemantics", level: 9,
        tactics: [
          "intro claim",
          "have impossible : false=true := claim (fun n => decide (n ≠ 0)) (by decide)",
          "cases impossible",
        ],
        result: "Refuted an invalid entailment using an explicit Boolean valuation",
      },
      {
        world: "normalization", level: 9,
        tactics: [
          "constructor",
          "intro implication v",
          "cases hp : p.eval v",
          "simp [Normal.eval,OdysseyNorm.correct,hp]",
          "simp [Normal.eval,OdysseyNorm.correct,hp,implication v hp]",
          "intro rejects v hp",
          "have invalid := rejects v",
          "simpa [Normal.eval,OdysseyNorm.correct,hp] using invalid",
        ],
        result: "Transferred entailment in both directions through the verified normalizer",
      },
      {
        world: "binarycoding", level: 8,
        tactics: [
          "induction n using Nat.binaryRec' with | zero => rfl | bit b n h ih => simp only [Nat.bits_append_bit n b h,readBits,ih]",
        ],
        result: "Decoded the canonical low-bit-first representation for every natural number",
      },
      {
        world: "interpolation", level: 8,
        tactics: [
          "refine ⟨interpolate s v r,?_,?_⟩",
          "exact ⟨degree_interpolate_lt r distinct,fun i hi => eval_interpolate_at_node r distinct hi⟩",
          "intro p hp",
          "exact eq_interpolate_of_eval_eq r distinct hp.1 hp.2",
        ],
        result: "Constructed the unique polynomial fitting the specified degree and sample conditions",
      },
      {
        world: "retractions", level: 8,
        tactics: [
          "refine ⟨fun x => ⟨p x,x,rfl⟩,?_,fun _ => rfl⟩",
          "rintro ⟨y,⟨x,rfl⟩⟩",
          "exact Subtype.ext (idem x)",
        ],
        result: "Split an arbitrary idempotent function through its image",
      },
      {
        world: "fiberclosure", level: 9,
        tactics: [
          "constructor",
          "intro closed a b obs",
          "have member : a ∈ fiberHull f {b} := ⟨b,rfl,obs.symm⟩",
          "rw [closed b] at member",
          "exact member",
          "intro injective x",
          "exact Set.preimage_image_eq _ injective",
        ],
        result: "Detected global injectivity by checking every singleton fiber closure",
      },
      {
        world: "couplings", level: 9,
        tactics: [
          "refine ⟨fun i => decide (i=0),fun _ => false,{true},?_,?_⟩",
          "simp [FiniteLaw.mismatch,FiniteLaw.twoPoint]",
          "simp [FiniteLaw.observe,FiniteLaw.twoPoint,abs_of_nonneg hp]",
        ],
        result: "Constructed a coupling attaining the event discrepancy bound for every parameter",
      },
      {
        world: "pathoptimization", level: 9,
        tactics: [
          "obtain ⟨ys,ok,h⟩ := OdysseyDP.attain xs",
          "refine ⟨ys,ok,?_,?_⟩",
          "rw [OdysseyDP.pair xs]",
          "exact h",
          "intro zs possible",
          "rw [h]",
          "exact OdysseyDP.upper xs zs possible",
        ],
        result: "Certified that the computed path score is attained and dominates every legal plan",
      },
      {
        world: "intervalfeasibility", level: 8,
        tactics: [
          "constructor",
          "rintro ⟨x,y,ha,hb,hc,hd⟩",
          "constructor <;> linarith",
          "rintro ⟨budget,shift⟩",
          "exact ⟨a,c-a,le_rfl,by linarith,by linarith,by linarith⟩",
        ],
        result: "Eliminated two real variables and reconstructed a feasible witness",
      },
      {
        world: "ringcharacteristic", level: 9,
        tactics: [
          "have da := (CharP.cast_eq_zero_iff K p 14).mp a",
          "have db := (CharP.cast_eq_zero_iff K p 21).mp b",
          "have common := Nat.dvd_gcd da db",
          "have d : p ∣ 7 := common",
          "rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp d with one | seven",
          "exact False.elim ((CharP.char_ne_one K p) one)",
          "exact seven",
        ],
        result: "Determined the characteristic of a field from two vanishing integers",
      },
      {
        world: "strategygames", level: 9,
        tactics: [
          "by_cases winner : ∃ a, ∀ b, pay a b=true",
          "exact Or.inl winner",
          "right",
          "apply OdysseyGame.pack pay",
          "intro a",
          "apply OdysseyGame.escape (pay a)",
          "exact fun h => winner ⟨a,h⟩",
        ],
        result: "Certified a winning move or a counterstrategy for an arbitrary Boolean game",
      },
      {
        world: "partialmaps", level: 9,
        tactics: [
          "constructor",
          "exact fun a b => ⟨back a b,round a b⟩",
          "intro x y b hx hy",
          "exact OdysseyPartial.unique dec b x y (back x b hx) (back y b hy)",
        ],
        result: "Recovered both directions of a partial encoder and the uniqueness of each decoded input",
      },
      {
        world: "certifieddivision", level: 9,
        tactics: [
          "have a := OdysseyDiv.rebuild d hd n",
          "have bound := OdysseyDiv.bound d hd n",
          "have q := OdysseyDiv.read n d _ _ hd a bound",
          "have standard := Nat.div_add_mod n d",
          "rw [q] at standard",
          "exact Prod.ext q.symm (Nat.add_left_cancel (a.symm.trans standard.symm))",
        ],
        result: "Identified the two outputs of a terminating subtraction algorithm with quotient and remainder",
      },
      {
        world: "linearprojections", level: 9,
        tactics: [
          "ext v",
          "have visible : p v∈LinearMap.range q := image ▸ ⟨v,rfl⟩",
          "have inKernel : v-p v∈LinearMap.ker q := kernel ▸ OdysseyProj.hidden p idem v",
          "symm",
          "exact OdysseyProj.visible q idemQ v (p v) (v-p v) visible inKernel (by abel)",
        ],
        result: "Recovered the complete linear projector from its image and kernel",
      },
    ];
    for (const example of examples) {
      await open(example.world, example.level);
      if (example.mistake) {
        await submit(example.mistake, { expectError: true });
        if (await completed.isVisible()) throw new Error("Incorrect mathematical argument completed " + example.world);
        results.push("Rejected the incomplete or misdirected argument in " + example.world);
      }
      for (const [index, tactic] of example.tactics.entries()) {
        await submit(tactic);
        if (example.partialAfter === index + 1) {
          await student.getByRole("button", { name: /Active Goal|当前目标/ }).last().waitFor();
          if (await completed.isVisible()) throw new Error("Partial solution completed " + example.world);
          results.push("Retained an open goal after valid intermediate steps in " + example.world);
        }
        if (example.hintAfter?.step === index + 1) await student.getByText(example.hintAfter.text).first().waitFor();
      }
      await completed.waitFor({ timeout: 120000 });
      results.push(example.result);
    }
    return results;
  } catch (error) {
    throw new Error([student.url(), ...results, await student.locator("main").innerText(), error.message].join("\n"));
  } finally {
    await context.close();
  }
}
