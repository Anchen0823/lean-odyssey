import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Topology

World "Limits"
Level 3
Title "有限个例外不影响极限"
Introduction "只有从 K 起的项已知相等。选出适用的阈值并处理未知的前缀。"

Statement (u : ℕ → ℝ) (a : ℝ) (K : ℕ) (fixed : ∀ n ≥ K, u n = a) : Filter.Tendsto u Filter.atTop (𝓝 a) := by
  Hint "使用 K 作见证，再把 u n 改写成 a。"
  Hint (hidden := true) "用 fixed n hn 替换第 n 项后，simp 可以算出相等两点的距离。"
  apply Metric.tendsto_atTop.mpr
  intro ε he
  exact ⟨K, fun n hn => by simpa [fixed n hn] using he⟩

Conclusion "有限前缀不出现在最后的误差估计中。"

/-- 给出带占位符的证明项，把尚缺的部分变成新目标。 -/
TacticDoc refine
NewTactic refine
