import Game.Metadata
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

World "RingCharacteristic"
Level 9
Title "挑战：由两个整数观测确定域特征"
Introduction "域中十四和二十一都映射为零。从这两条观测证明域的特征必为七。\n\n十四和二十一是在域中等于零的自然数。要确定的是域的特征本身。 需要回看相关练习时，可打开[多次使用素数幂](../ringcharacteristic/7)。"

Statement (K : Type*) [Field K] (p : ℕ) [CharP K p] (a : ((14:ℕ):K)=0) (b : ((21:ℕ):K)=0) : p=7 := by
  have da := (CharP.cast_eq_zero_iff K p 14).mp a
  have db := (CharP.cast_eq_zero_iff K p 21).mp b
  have common := Nat.dvd_gcd da db
  have d : p ∣ 7 := common
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp d with one | seven
  · exact False.elim ((CharP.char_ne_one K p) one)
  · exact seven

Conclusion "多个消失系数给出公共整除条件，非平凡域的特征不能是一。"

/-- 非平凡环的特征不能等于一。 -/
TheoremDoc CharP.char_ne_one as "CharP.char_ne_one" in "环与商环"
NewTheorem CharP.char_ne_one
