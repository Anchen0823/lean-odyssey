import Game.Metadata
import Mathlib.Data.Nat.GCD.Basic

World "Gcd"
Level 8
Title "挑战：消去互素因子"
Introduction "矿洞的最后一份记录指出 a 整除乘积 b * c，且 a 与 b 互素。管理员希望核验由此能否得出 a 整除 c。\n\n这是独立挑战。请根据本世界学过的互素和整除知识选择证明路线。"

Statement (a b c : Nat) (hab : Nat.Coprime a b) (h : a ∣ b * c) : a ∣ c := by
  exact Nat.Coprime.dvd_of_dvd_mul_left hab h

Conclusion "互素条件排除了因子 b 对 a 的整除贡献，因此 a 必须整除 c。这个结论是许多模运算与素因数论证的基础。"

/-- 若 a 与 b 互素且 a 整除 b*c，则 a 整除 c。 -/
TheoremDoc Nat.Coprime.dvd_of_dvd_mul_left as "Nat.Coprime.dvd_of_dvd_mul_left" in "自然数与整除"
NewTheorem Nat.Coprime.dvd_of_dvd_mul_left
