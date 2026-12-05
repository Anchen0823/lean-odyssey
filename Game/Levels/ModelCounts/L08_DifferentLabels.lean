import Game.Metadata
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

World "ModelCounts"
Level 8
Title "挑战：有序且不重复的两个选择"
Introduction "调度员要从有限编号表 s 中选出两个不同编号，分别安排到第一、第二位置。两种顺序不能混为一谈。\n\n`s.offDiag` 表示由 s 中不同元素构成的有序对集合。这是独立挑战，请证明它的基数等于题面给出的公式。"

Statement {α : Type*} (s : Finset α) : s.offDiag.card = s.card*(s.card-1) := by
  rw [Finset.offDiag_card,Nat.mul_sub,Nat.mul_one]

Conclusion "先选第一项，再从其余元素中选第二项，得到 n(n−1)。这一公式统计有序对，因此与此前无序二元组的计数相差一个顺序因素。"

/-- 有序选取两个不同元素的数量。 -/
TheoremDoc Finset.offDiag_card as "Finset.offDiag_card" in "有限计数"

/-- 自然数的左乘对截断减法分配。 -/
TheoremDoc Nat.mul_sub as "Nat.mul_sub" in "有限计数"

/-- 乘以一保持原自然数。 -/
TheoremDoc Nat.mul_one as "Nat.mul_one" in "有限计数"
NewTheorem Finset.offDiag_card Nat.mul_sub Nat.mul_one
