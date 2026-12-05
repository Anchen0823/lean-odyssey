import Game.Metadata
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology NNReal

World "MetricGeometry"
Level 7
Title "压缩映射的不动点唯一"
Introduction "不用假设空间完备，由严格小于一的误差倍率证明两个给定的不动点相同。\n\n相关练习：[复合映射的误差倍率](../metricgeometry/6)。"

Statement {α : Type*} [MetricSpace α] {K : ℝ≥0} (f : α → α) (hf : ContractingWith K f) (x y : α) (hx : f x=x) (hy : f y=y) : x=y := by
  Hint "若两点不同，它们的正距离不能小于等于自身的严格缩小。输入 `have bound := hf.toLipschitzWith.dist_le_mul x y`。"
  Hint (hidden := true) "把两个不动点的等式代入 Lipschitz 距离界。"
  have bound := hf.toLipschitzWith.dist_le_mul x y
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [hx,hy] at {bound}`。"
  rw [hx,hy] at bound
  Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have small : (K:ℝ) < 1 := hf.1`。"
  have small : (K:ℝ) < 1 := hf.1
  Hint (strict := true) "假设所求结论不成立，从这个新假设推出矛盾。"
  Hint (strict := true) (hidden := true) "输入 `by_contra neq`。"
  by_contra neq
  Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have positive := dist_pos.mpr neq`。"
  have positive := dist_pos.mpr neq
  Hint (strict := true) "把含乘法的等式或不等式与已有条件一起整理。方括号中的事实也参与计算。输入 `nlinarith [mul_pos (sub_pos.mpr {small}) {positive}]`。"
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
