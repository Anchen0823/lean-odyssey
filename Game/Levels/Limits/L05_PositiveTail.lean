import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Topology

World "Limits"
Level 5
Title "极限为正时尾部为正"
Introduction "导航员只知道一组读数收敛到正数 a，想确认从某次观测开始，读数就不会再落到零或负数一侧。\n\n收敛本身只控制距离。你需要选择一个误差半径，使 a 的整个邻域都位于零的右侧，再利用绝对值的下界。"

Statement (u : ℕ → ℝ) (a : ℝ) (ha : 0 < a) (hu : Filter.Tendsto u Filter.atTop (𝓝 a)) : ∃ N, ∀ n ≥ N, 0 < u n := by
  Hint "从 hu 中取出误差半径 a / 2 对应的尾部估计；ha 能证明半径为正。"
  Hint (hidden := true) "将尾部估计 `rw [Real.dist_eq, abs_lt] at h` 后，`h.1` 给出差的严格下界；用 `linarith` 推出读数为正。"
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu (a / 2) (by linarith)
  refine ⟨N, ?_⟩
  intro n hn
  have h := hN n hn
  rw [Real.dist_eq, abs_lt] at h
  linarith [h.1]

Conclusion "正极限保证数列最终为正，但不保证前面每项都为正。这里用 a / 2 作为半径，将极限与零之间的间隔转化为严格下界。"

/-- 将严格的绝对值上界拆成严格的下界和上界。 -/
TheoremDoc abs_lt as "abs_lt" in "极限与级数"
NewTheorem abs_lt
