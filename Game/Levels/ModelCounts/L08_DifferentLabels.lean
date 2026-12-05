import Game.Metadata
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

World "ModelCounts"
Level 8
Title "挑战：有序且不重复的两个选择"
Introduction "一个有限候选表中取两个不同标签，保留先后顺序。推导不用逐一枚举的计数式。\n\n两个位置有先后，还要求标签不同；把同一标签用两次的记录不合格。 需要回看相关练习时，可打开[第二步选择数依赖第一步](../modelcounts/7)。"

Statement {α : Type*} (s : Finset α) : s.offDiag.card = s.card*(s.card-1) := by
  rw [Finset.offDiag_card,Nat.mul_sub,Nat.mul_one]

Conclusion "去掉对角线等于给第二个位置排除第一个已选标签。"

/-- 有序选取两个不同元素的数量。 -/
TheoremDoc Finset.offDiag_card as "Finset.offDiag_card" in "有限集合"

/-- 自然数的左乘对截断减法分配。 -/
TheoremDoc Nat.mul_sub as "Nat.mul_sub" in "有限集合"

/-- 乘以一保持原自然数。 -/
TheoremDoc Nat.mul_one as "Nat.mul_one" in "有限集合"
NewTheorem Finset.offDiag_card Nat.mul_sub Nat.mul_one
