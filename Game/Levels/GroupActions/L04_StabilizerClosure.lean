import Game.Metadata
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Prime.Basic

open MulAction

World "GroupActions"
Level 4
Title "稳定状态的相对操作"
Introduction "机关处于状态 x 时，有些操作虽然不是恒等操作，却不会改变当前的外观。档案员将这些操作归入 `stabilizer G x`，即 x 的稳定子。\n\n稳定子是 G 的子群。因此，如果 a、b 都属于稳定子，那么撤销 a 与执行 b 所组成的相对操作仍属于稳定子。"

Statement {G X : Type*} [Group G] [MulAction G X] (a b : G) (x : X) (ha : a ∈ stabilizer G x) (hb : b ∈ stabilizer G x) : a⁻¹*b ∈ stabilizer G x := by
  Hint "分别找出子群的 `inv_mem` 和 `mul_mem` 规则。"
  Hint (hidden := true) "`exact (stabilizer G x).mul_mem ((stabilizer G x).inv_mem ha) hb`。"
  exact (stabilizer G x).mul_mem ((stabilizer G x).inv_mem ha) hb

Conclusion "稳定子描述了在当前状态上无法观察到的操作。它对乘法与取逆封闭，因此这些操作的组合也不会改变 x。"

/-- 作用后保持给定点不动的群元素组成的子群。 -/
DefinitionDoc MulAction.stabilizer as "MulAction.stabilizer" in "群与环"

/-- 稳定子成员关系可以写成状态不变的等式。 -/
TheoremDoc MulAction.mem_stabilizer_iff as "MulAction.mem_stabilizer_iff" in "群作用与指数"
NewDefinition MulAction.stabilizer

/-- 子群对逆操作封闭。 -/
TheoremDoc InvMemClass.inv_mem as "InvMemClass.inv_mem" in "群作用与指数"

/-- 子群对乘法封闭。 -/
TheoremDoc MulMemClass.mul_mem as "MulMemClass.mul_mem" in "群作用与指数"
NewTheorem MulAction.mem_stabilizer_iff InvMemClass.inv_mem MulMemClass.mul_mem
