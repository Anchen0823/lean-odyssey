import Game.Metadata
import Mathlib.Data.Nat.GCD.Basic

World "Gcd"
Level 6
Title "给一个输入加上整倍数"
Introduction "把一次欧几里得变形推广到任意自然数倍。\n\n相关练习：[走完一次辗转相除](../gcd/5)。"

Statement (a b k : Nat) : Nat.gcd a (b + k * a) = Nat.gcd a b := by
  Hint "固定第一个输入 a；第二个输入的变化量是 a 的倍数。"
  Hint (hidden := true) "Nat.gcd_add_mul_right_right 的第二个参数是未变换的 b。 输入 `exact Nat.gcd_add_mul_right_right a b k`。"
  exact Nat.gcd_add_mul_right_right a b k

Conclusion "公因数集合对这种行变换保持不变。"

/-- 在第二个参数中加上第一个参数的整数倍保留 gcd。 -/
TheoremDoc Nat.gcd_add_mul_right_right as "Nat.gcd_add_mul_right_right" in "自然数与整除"
NewTheorem Nat.gcd_add_mul_right_right
