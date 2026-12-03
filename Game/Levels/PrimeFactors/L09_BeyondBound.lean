import Game.Metadata
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite

World "PrimeFactors"
Level 9
Title "挑战：越过任意素数上界"
Introduction "为任意自然数界构造更大的素数，连接因数存在性与阶乘加一的障碍。\n\n给定的上界可以任意大，你选出的数仍需同时满足更大和为素数。 需要回看相关练习时，可打开[比较两份候选分解](../primefactors/7)。"

Statement (n : ℕ) : ∃ p, n < p ∧ Nat.Prime p := by
  have different : n.factorial + 1 ≠ 1 := by have := Nat.factorial_pos n; omega
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd different
  refine ⟨p, ?_, hp⟩
  by_contra h
  have old := Nat.dvd_factorial hp.pos (by omega : p ≤ n)
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right old).mpr hd)

Conclusion "任意候选上界都能被一个素数超过，因此素数没有最大元。"

/-- 不等于 1 的自然数具有素因数。 -/
TheoremDoc Nat.exists_prime_and_dvd as "Nat.exists_prime_and_dvd" in "素因数与整除"

/-- 每个自然数的阶乘都是正数。 -/
TheoremDoc Nat.factorial_pos as "Nat.factorial_pos" in "素因数与整除"
NewTheorem Nat.exists_prime_and_dvd Nat.factorial_pos
