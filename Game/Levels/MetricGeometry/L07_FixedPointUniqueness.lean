import Game.Metadata
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology NNReal

World "MetricGeometry"
Level 7
Title "压缩映射的不动点唯一"
Introduction "不用假设空间完备，由严格小于一的误差倍率证明两个给定的不动点相同。"

Statement {α : Type*} [MetricSpace α] {K : ℝ≥0} (f : α → α) (hf : ContractingWith K f) (x y : α) (hx : f x=x) (hy : f y=y) : x=y := by
  Hint "若两点不同，它们的正距离不能小于等于自身的严格缩小。"
  Hint (hidden := true) "把两个不动点的等式代入 Lipschitz 距离界。"
  have bound := hf.toLipschitzWith.dist_le_mul x y
  rw [hx,hy] at bound
  have small : (K:ℝ) < 1 := hf.1
  by_contra neq
  have positive := dist_pos.mpr neq
  nlinarith [mul_pos (sub_pos.mpr small) positive]

Conclusion "完备性影响存在性，这个唯一性证明仅用到距离界。"

/-- 倍率严格小于一的 Lipschitz 自映射。 -/
DefinitionDoc ContractingWith as "ContractingWith" in "极限与微积分"

/-- 读取压缩映射的距离控制条件。 -/
TheoremDoc ContractingWith.toLipschitzWith as "ContractingWith.toLipschitzWith" in "度量与连续性"
NewDefinition ContractingWith

/-- 两个严格正数的乘积严格为正。 -/
TheoremDoc mul_pos as "mul_pos" in "度量与连续性"
NewTheorem ContractingWith.toLipschitzWith mul_pos
