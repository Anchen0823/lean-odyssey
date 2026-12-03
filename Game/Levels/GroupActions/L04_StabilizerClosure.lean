import Game.Metadata
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Prime.Basic

open MulAction

World "GroupActions"
Level 4
Title "稳定状态的相对操作"
Introduction "若 a 与 b 都保持 x 不动，证明先做 b 再撤销 a 也保持 x 不动。\n\n相关练习：[拼接两段可达路径](../groupactions/3)。"

Statement {G X : Type*} [Group G] [MulAction G X] (a b : G) (x : X) (ha : a ∈ stabilizer G x) (hb : b ∈ stabilizer G x) : a⁻¹*b ∈ stabilizer G x := by
  Hint "稳定子是群的子群。"
  Hint (hidden := true) "分别使用对子群逆和乘法的封闭性。 输入 `exact (stabilizer G x).mul_mem ((stabilizer G x).inv_mem ha) hb`。"
  exact (stabilizer G x).mul_mem ((stabilizer G x).inv_mem ha) hb

Conclusion "稳定子内部的相对位移仍不可观测。"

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
