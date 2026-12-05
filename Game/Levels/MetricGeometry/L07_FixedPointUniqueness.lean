import Game.Metadata
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology NNReal

World "MetricGeometry"
Level 7
Title "压缩映射的不动点唯一"
Introduction "导航仪反复应用修正函数 f，希望稳定在一个满足 f x=x 的位置。工程师已经知道 f 是压缩映射，却发现两份档案声称找到了不同的不动点。\n\n`ContractingWith K f` 包含 Lipschitz 距离界以及 K<1。若两个点都是不动点，它们的距离在应用 f 后应当保持不变；但严格压缩要求正距离变小。"

Statement {α : Type*} [MetricSpace α] {K : ℝ≥0} (f : α → α) (hf : ContractingWith K f) (x y : α) (hx : f x=x) (hy : f y=y) : x=y := by
  Hint "从 `hf.toLipschitzWith.dist_le_mul x y` 取得距离界，再用 hx、hy 代入不动点性质。"
  Hint (hidden := true) "假设 x≠y，用 `dist_pos.mpr` 得到正距离，结合 `(K:ℝ)<1` 和 `mul_pos (sub_pos.mpr small) positive` 推出矛盾。"
  have bound := hf.toLipschitzWith.dist_le_mul x y
  rw [hx,hy] at bound
  have small : (K:ℝ) < 1 := hf.1
  by_contra neq
  have positive := dist_pos.mpr neq
  nlinarith [mul_pos (sub_pos.mpr small) positive]

Conclusion "压缩映射至多有一个不动点。这里已经给出两个候选点，所以只需要证明唯一性，并不需要空间完备；完备性主要用于后面构造不动点。"

/-- 倍率严格小于一的 Lipschitz 自映射。 -/
DefinitionDoc ContractingWith as "ContractingWith" in "极限与微积分"

/-- 读取压缩映射的距离控制条件。 -/
TheoremDoc ContractingWith.toLipschitzWith as "ContractingWith.toLipschitzWith" in "度量与连续性"
NewDefinition ContractingWith

/-- 两个严格正数的乘积严格为正。 -/
TheoremDoc mul_pos as "mul_pos" in "度量与连续性"
NewTheorem ContractingWith.toLipschitzWith mul_pos
