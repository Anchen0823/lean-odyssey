import Game.Metadata
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Nat.Prime.Basic

open MulAction

World "GroupActions"
Level 7
Title "计数状态与稳定操作"
Introduction "神殿的操作群是有限的。档案员想统计所有操作，同时了解这些操作能够产生多少种不同状态，以及有多少操作会使起点保持不变。\n\n轨道–稳定子定理将这两个数量联系起来。Mathlib 提供了轨道与稳定子的积类型到整个群的等价，可以将它直接转化为有限基数等式。"

Statement {G X : Type*} [Group G] [MulAction G X] [Finite G] (x : X) : Nat.card (orbit G x)*Nat.card (stabilizer G x)=Nat.card G := by
  Hint "先用 `rw [← Nat.card_prod]`，将两个基数的乘积改写为积类型的基数。"
  Hint (hidden := true) "`exact Nat.card_congr (orbitProdStabilizerEquivGroup G x)`。"
  rw [← Nat.card_prod]
  exact Nat.card_congr (orbitProdStabilizerEquivGroup G x)

Conclusion "轨道大小乘稳定子大小等于群的阶。每个可达状态对应同样数量的操作，即稳定子的大小。"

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
