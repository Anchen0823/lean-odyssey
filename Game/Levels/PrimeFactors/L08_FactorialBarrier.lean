import Game.Metadata
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite

World "PrimeFactors"
Level 8
Title "挑战：阶乘加一排除旧素数"
Introduction "一个素数整除 n!+1。证明它不可能出现在从 1 到 n 的因子中。"

Statement (n p : ℕ) (hp : p.Prime) (hd : p ∣ n.factorial + 1) : n < p := by
  by_contra h
  have small : p ≤ n := by omega
  have old := Nat.dvd_factorial hp.pos small
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right old).mpr hd)

Conclusion "阶乘与阶乘加一相差一，素数无法同时整除它们。"

/-- 不超过 n 的正整数都整除 n!。 -/
TheoremDoc Nat.dvd_factorial as "Nat.dvd_factorial" in "素因数与整除"

/-- 已知整除一个加数，可以在整除总和与整除另一加数之间转换。 -/
TheoremDoc Nat.dvd_add_iff_right as "Nat.dvd_add_iff_right" in "素因数与整除"
NewTheorem Nat.dvd_factorial Nat.dvd_add_iff_right
