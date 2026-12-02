import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology

World "Continuity"
Level 6
Title "沿着复合逆向选择两个半径"
Introduction "先让外层函数给出所需精度，再让内层函数满足这一精度。"

Statement (f g : ℝ → ℝ) (a : ℝ) (hf : ContinuousAt f a) (hg : ContinuousAt g (f a)) : ContinuousAt (fun x => g (f x)) a := by
  Hint "对 hg 使用 ε，得到的半径才是调用 hf 时的误差。"
  Hint (hidden := true) "用 outer (inner hx) 把两条控制联系起来。"
  apply Metric.continuousAt_iff.mpr
  intro ε he
  obtain ⟨r, hr, outer⟩ := Metric.continuousAt_iff.mp hg ε he
  Hint "现在外层要求输入距离小于 {r}。在内层函数的连续性中应当传入哪个误差？"
  obtain ⟨δ, hd, inner⟩ := Metric.continuousAt_iff.mp hf r hr
  exact ⟨δ, hd, fun _ hx => outer (inner hx)⟩

Conclusion "复合中的数据从内向外流动，误差要求从外向内传递。"
