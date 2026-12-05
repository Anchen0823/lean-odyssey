import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology

World "Continuity"
Level 1
Title "从连续性读出输入半径"
Introduction "分析之海的导航仪把位置 x 转换为读数 f x。绘图师给出输出端允许的误差 ε，希望知道输入端最多能偏离参考点 a 多远。\n\n`ContinuousAt f a` 表示 f 在 a 连续。给任意 ε > 0，都要找到 δ > 0，使所有距离 a 小于 δ 的输入，其输出距离 f a 都小于 ε。先从连续性假设读出半径，再将距离换成绝对值。"

Statement (f : ℝ → ℝ) (a : ℝ) (hf : ContinuousAt f a) (ε : ℝ) (he : 0 < ε) : ∃ δ > 0, ∀ x, |x-a| < δ → |f x-f a| < ε := by
  Hint "使用 `Metric.continuousAt_iff.mp hf ε he`，取出半径、正性与输入输出之间的距离控制。"
  Hint (hidden := true) "`obtain ⟨δ, hd, h⟩ := ...` 后，用 `Real.dist_eq` 将输入假设与输出估计中的距离分别转换成绝对值。"
  obtain ⟨δ, hd, h⟩ := Metric.continuousAt_iff.mp hf ε he
  exact ⟨δ, hd, fun x hx => by simpa only [Real.dist_eq] using h (x := x) (by simpa only [Real.dist_eq] using hx)⟩

Conclusion "δ 可以依赖参考点 a 和要求的精度 ε，但不能等到具体输入 x 确定后才选择。这个量词顺序与数列极限的阈值选择相似。"

/-- 把度量空间中的点连续写成正半径之间的误差控制。 -/
TheoremDoc Metric.continuousAt_iff as "Metric.continuousAt_iff" in "度量与连续性"
NewTheorem Metric.continuousAt_iff
