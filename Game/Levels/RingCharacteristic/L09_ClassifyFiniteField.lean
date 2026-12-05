import Game.Metadata
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

World "RingCharacteristic"
Level 9
Title "挑战：由两个整数观测确定域特征"
Introduction "神殿最后一台域计算器的特征未知。维修师只知道自然数 14 与 21 在这个域中的像都为零。\n\n这是独立综合挑战。根据两份观测以及域的性质，证明特征必为 7。"

Statement (K : Type*) [Field K] (p : ℕ) [CharP K p] (a : ((14:ℕ):K)=0) (b : ((21:ℕ):K)=0) : p=7 := by
  have da := (CharP.cast_eq_zero_iff K p 14).mp a
  have db := (CharP.cast_eq_zero_iff K p 21).mp b
  have common := Nat.dvd_gcd da db
  have d : p ∣ 7 := common
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp d with one | seven
  · exact False.elim ((CharP.char_ne_one K p) one)
  · exact seven

Conclusion "特征必须同时整除 14 与 21，因此整除它们的最大公约数 7。域的特征不能是 1，剩下的唯一候选就是 7。"

/-- 非平凡环的特征不能等于一。 -/
TheoremDoc CharP.char_ne_one as "CharP.char_ne_one" in "环的特征与幂映射"
NewTheorem CharP.char_ne_one
