import Game.Metadata
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

World "RingCharacteristic"
Level 2
Title "自然数读数的碰撞"
Introduction "说明两个自然数在特征 p 的环中有相同像当且仅当它们除以 p 的余数相同。\n\n相关练习：[何时一个自然数系数消失](../ringcharacteristic/1)。"

Statement (R : Type*) [Ring R] (p a b : ℕ) [CharP R p] : (a:R)=(b:R) ↔ a%p=b%p := by
  Hint "比较两个读数需要同一模数。输入 `exact CharP.cast_eq_iff_mod_eq R p`。"
  Hint (hidden := true) "CharP.cast_eq_iff_mod_eq 把比较转成余数。"
  exact CharP.cast_eq_iff_mod_eq R p

Conclusion "即使数值不为零，不同自然数仍然可能表示同一环元素。"

/-- 环中自然数系数相等当且仅当它们模特征相等。 -/
TheoremDoc CharP.cast_eq_iff_mod_eq as "CharP.cast_eq_iff_mod_eq" in "环与商环"
NewTheorem CharP.cast_eq_iff_mod_eq
