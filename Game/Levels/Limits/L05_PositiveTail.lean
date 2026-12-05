import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Topology

World "Limits"
Level 5
Title "极限为正时尾部为正"
Introduction "为正极限选择合适的误差半径，排除尾部的非正项。\n\n相关练习：[删去首项](../limits/4)。"

Statement (u : ℕ → ℝ) (a : ℝ) (ha : 0 < a) (hu : Filter.Tendsto u Filter.atTop (𝓝 a)) : ∃ N, ∀ n ≥ N, 0 < u n := by
  Hint "取半径 a / 2，再从绝对值不等式抽取下界。输入 `obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu (a / 2) (by linarith)`。"
  Hint (hidden := true) "用 abs_lt 的左半边得到 -(a/2) < u n - a。"
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu (a / 2) (by linarith)
  Hint (strict := true) "先交出已知的构造。每个 ?_ 都会成为一个仍需证明的目标。输入 `refine ⟨{N}, ?_⟩`。"
  refine ⟨N, ?_⟩
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro n hn`。"
  intro n hn
  Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have h := {hN} {n} {hn}`。"
  have h := hN n hn
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [Real.dist_eq, abs_lt] at {h}`。"
  rw [Real.dist_eq, abs_lt] at h
  Hint (strict := true) "把当前目标与已有的线性等式、不等式一起比较。若额外提供了事实，放在方括号内。输入 `linarith [{h}.1]`。"
  linarith [h.1]

Conclusion "极限和零之间的空隙决定了可用的半径。"

/-- 将严格的绝对值上界拆成严格的下界和上界。 -/
TheoremDoc abs_lt as "abs_lt" in "极限与级数"
NewTheorem abs_lt
