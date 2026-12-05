import Game.Metadata
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite

World "PrimeFactors"
Level 9
Title "挑战：越过任意素数上界"
Introduction "档案员怀疑素数记录最终会有最后一页。你需要证明，无论给出多大的自然数界 n，都能找到一个超过它的素数。\n\n这是本世界的独立综合挑战。题面要求交出一个自然数 p，以及 n < p 和 p.Prime 的证明。"

Statement (n : ℕ) : ∃ p, n < p ∧ Nat.Prime p := by
  have different : n.factorial + 1 ≠ 1 := by have := Nat.factorial_pos n; omega
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd different
  refine ⟨p, ?_, hp⟩
  by_contra h
  have old := Nat.dvd_factorial hp.pos (by omega : p ≤ n)
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right old).mpr hd)

Conclusion "任意上界都能被新的素数超过。利用 n! + 1 的素因子和上一关的障碍，就能证明素数没有最大元；不需要假设 n! + 1 本身是素数。"

/-- 不等于 1 的自然数具有素因数。 -/
TheoremDoc Nat.exists_prime_and_dvd as "Nat.exists_prime_and_dvd" in "素因数与整除"

/-- 每个自然数的阶乘都是正数。 -/
TheoremDoc Nat.factorial_pos as "Nat.factorial_pos" in "素因数与整除"
NewTheorem Nat.exists_prime_and_dvd Nat.factorial_pos
