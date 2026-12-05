import Game.Metadata
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology NNReal

World "MetricGeometry"
Level 6
Title "复合映射的误差倍率"
Introduction "两台导航设备依次处理位置数据，第一台最多把距离放大 K 倍，第二台最多放大 L 倍。工程师希望控制整个系统的输出误差。\n\n`LipschitzWith K f` 表示任意两点的输出距离不超过输入距离乘 K，其中 `ℝ≥0` 是非负实数类型。将两个距离界依次连接，即得到复合映射的倍率。"

Statement {α β γ : Type*} [MetricSpace α] [MetricSpace β] [MetricSpace γ] {K L : ℝ≥0} (f : α → β) (g : β → γ) (hf : LipschitzWith K f) (hg : LipschitzWith L g) (x y : α) : dist (g (f x)) (g (f y)) ≤ (L:ℝ)*K*dist x y := by
  Hint "先使用外层映射的距离界，再利用内层映射的距离界；注意 g 在 f 之后作用。"
  Hint (hidden := true) "`simpa using (hg.comp hf).dist_le_mul x y`。"
  simpa using (hg.comp hf).dist_le_mul x y

Conclusion "复合映射的 Lipschitz 常数可以取 L*K。这给多级系统提供了统一的误差传播估计，不必逐点重新计算。"

/-- 用全局非负常数约束距离的放大倍率。 -/
DefinitionDoc LipschitzWith as "LipschitzWith" in "极限与微积分"

/-- 把距离倍率应用于具体输入。 -/
TheoremDoc LipschitzWith.dist_le_mul as "LipschitzWith.dist_le_mul" in "度量与连续性"

/-- 复合映射的距离倍率可以取各倍率的乘积。 -/
TheoremDoc LipschitzWith.comp as "LipschitzWith.comp" in "度量与连续性"
NewDefinition LipschitzWith
NewTheorem LipschitzWith.dist_le_mul LipschitzWith.comp
