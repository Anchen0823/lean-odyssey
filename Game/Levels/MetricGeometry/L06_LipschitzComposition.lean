import Game.Metadata
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology NNReal

World "MetricGeometry"
Level 6
Title "复合映射的误差倍率"
Introduction "两个 Lipschitz 映射依次作用时，推导输出距离的乘法界。\n\n相关练习：[两个开球不能重叠](../metricgeometry/5)。"

Statement {α β γ : Type*} [MetricSpace α] [MetricSpace β] [MetricSpace γ] {K L : ℝ≥0} (f : α → β) (g : β → γ) (hf : LipschitzWith K f) (hg : LipschitzWith L g) (x y : α) : dist (g (f x)) (g (f y)) ≤ (L:ℝ)*K*dist x y := by
  Hint "先控制外层输出，再控制内层距离。输入 `simpa using (hg.comp hf).dist_le_mul x y`。"
  Hint (hidden := true) "(hg.comp hf).dist_le_mul 给出复合映射的界。"
  simpa using (hg.comp hf).dist_le_mul x y

Conclusion "每次变换的误差倍率会相乘。"

/-- 用全局非负常数约束距离的放大倍率。 -/
DefinitionDoc LipschitzWith as "LipschitzWith" in "极限与微积分"

/-- 把距离倍率应用于具体输入。 -/
TheoremDoc LipschitzWith.dist_le_mul as "LipschitzWith.dist_le_mul" in "度量与连续性"

/-- 复合映射的距离倍率可以取各倍率的乘积。 -/
TheoremDoc LipschitzWith.comp as "LipschitzWith.comp" in "度量与连续性"
NewDefinition LipschitzWith
NewTheorem LipschitzWith.dist_le_mul LipschitzWith.comp
