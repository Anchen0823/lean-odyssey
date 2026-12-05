import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology

World "Continuity"
Level 1
Title "从连续性读出输入半径"
Introduction "给定输出容差，从点连续性的定义取出输入半径，并把距离换成绝对值。\n\n相关练习：[为递减倒数列选阈值](../limits/7)。"

Statement (f : ℝ → ℝ) (a : ℝ) (hf : ContinuousAt f a) (ε : ℝ) (he : 0 < ε) : ∃ δ > 0, ∀ x, |x-a| < δ → |f x-f a| < ε := by
  Hint "Metric.continuousAt_iff 给出 δ 的存在性和严格正性。输入 `obtain ⟨δ, hd, h⟩ := Metric.continuousAt_iff.mp hf ε he`。"
  Hint (hidden := true) "取出 ⟨δ, hd, h⟩ 后，两次使用 Real.dist_eq 改写相应距离。"
  obtain ⟨δ, hd, h⟩ := Metric.continuousAt_iff.mp hf ε he
  Hint (strict := true) "这一步可用 `Real.dist_eq`。两个实数的距离等于它们的差的绝对值。"
  Hint (strict := true) (hidden := true) "输入 `exact ⟨{δ}, {hd}, fun x hx => by simpa only [Real.dist_eq] using {h} (x := x) (by simpa only [Real.dist_eq] using hx)⟩`。"
  exact ⟨δ, hd, fun x hx => by simpa only [Real.dist_eq] using h (x := x) (by simpa only [Real.dist_eq] using hx)⟩

Conclusion "选出的 δ 可以依赖 a 和 ε，但不能随待检查的 x 改变。"

/-- 把度量空间中的点连续写成正半径之间的误差控制。 -/
TheoremDoc Metric.continuousAt_iff as "Metric.continuousAt_iff" in "度量与连续性"
NewTheorem Metric.continuousAt_iff
