import Game.Metadata
import Mathlib.Data.Nat.GCD.Basic

World "Gcd"
Level 8
Title "挑战：消去互素因子"
Introduction "在乘积中识别可被互素条件排除的因子。\n\n结论里的整除关系要落在指定的因子上。先辨清谁与谁互素。 需要回看相关练习时，可打开[互素只允许公因数一](../gcd/7)。"

Statement (a b c : Nat) (hab : Nat.Coprime a b) (h : a ∣ b * c) : a ∣ c := by
  exact Nat.Coprime.dvd_of_dvd_mul_left hab h

Conclusion "互素性让不可从 b 获得的因子全部来自 c。"

/-- 若 a 与 b 互素且 a 整除 b*c，则 a 整除 c。 -/
TheoremDoc Nat.Coprime.dvd_of_dvd_mul_left as "Nat.Coprime.dvd_of_dvd_mul_left" in "自然数与整除"
NewTheorem Nat.Coprime.dvd_of_dvd_mul_left
