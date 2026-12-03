import Game.Metadata
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Prime.Basic

open MulAction

World "GroupActions"
Level 7
Title "计数状态与稳定操作"
Introduction "有限群中，将可达状态数乘保持起点不动的操作数，证明恰等于群的阶。\n\n相关练习：[相交的轨道相同](../groupactions/6)。"

Statement {G X : Type*} [Group G] [MulAction G X] [Finite G] (x : X) : Nat.card (orbit G x)*Nat.card (stabilizer G x)=Nat.card G := by
  Hint "使用轨道与稳定子的积到群元素的等价。输入 `rw [← Nat.card_prod]`。"
  Hint (hidden := true) "基数乘法把积类型上的等价转化为等式。"
  rw [← Nat.card_prod]
  Hint (strict := true) "这一步可用 `Nat.card_congr`。类型等价保持自然数基数。"
  Hint (strict := true) (hidden := true) "输入 `exact Nat.card_congr (orbitProdStabilizerEquivGroup G x)`。"
  exact Nat.card_congr (orbitProdStabilizerEquivGroup G x)

Conclusion "即使轨道没有自然编号，也可以利用等价来计数。"

/-- 轨道与稳定子的大小相乘得到有限群的阶。 -/
theorem OdysseyAction.multiplicity {G X : Type*} [Group G] [MulAction G X] [Finite G] (x : X) : Nat.card (orbit G x)*Nat.card (stabilizer G x)=Nat.card G :=
  MyGame.GroupActions.level7 (G:=G) x

/-- 轨道与稳定子的大小相乘得到有限群的阶。 -/
TheoremDoc OdysseyAction.multiplicity as "OdysseyAction.multiplicity" in "群作用与指数"

/-- 轨道与稳定子的积同群元素之间的等价。 -/
DefinitionDoc MulAction.orbitProdStabilizerEquivGroup as "MulAction.orbitProdStabilizerEquivGroup" in "群与环"

/-- 积类型的自然数基数按乘法计算。 -/
TheoremDoc Nat.card_prod as "Nat.card_prod" in "群作用与指数"

/-- 类型等价保持自然数基数。 -/
TheoremDoc Nat.card_congr as "Nat.card_congr" in "群作用与指数"

NewTheorem OdysseyAction.multiplicity Nat.card_prod Nat.card_congr

/-- 以自然数表示类型的大小，在有限群中用于数元素和状态。 -/
DefinitionDoc Nat.card as "Nat.card" in "群与环"
NewDefinition MulAction.orbitProdStabilizerEquivGroup Nat.card
