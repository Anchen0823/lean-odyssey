import Game.Metadata
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

World "RingCharacteristic"
Level 2
Title "自然数读数的碰撞"
Introduction "档案员发现，两个不同的自然数可能被神殿的计算器读成同一个环元素。他希望了解这种碰撞由什么决定。\n\n在特征 p 的环中，两个自然数的像相等，恰好对应它们模 p 的余数相等。这将此前的同余算术与环中的自然数嵌入联系起来。"

Statement (R : Type*) [Ring R] (p a b : ℕ) [CharP R p] : (a:R)=(b:R) ↔ a%p=b%p := by
  Hint "比较目标中的两个等式，找到直接描述自然数转换判等的定理。"
  Hint (hidden := true) "`exact CharP.cast_eq_iff_mod_eq R p`。"
  exact CharP.cast_eq_iff_mod_eq R p

Conclusion "自然数嵌入环的碰撞由特征决定。当 p 为零时，Lean 的自然数取模约定也使这项刻画成立。"

/-- 环中自然数系数相等当且仅当它们模特征相等。 -/
TheoremDoc CharP.cast_eq_iff_mod_eq as "CharP.cast_eq_iff_mod_eq" in "环的特征与幂映射"
NewTheorem CharP.cast_eq_iff_mod_eq
