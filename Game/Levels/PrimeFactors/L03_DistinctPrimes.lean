import Game.Metadata
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite

World "PrimeFactors"
Level 3
Title "不同素数没有非平凡公因子"
Introduction "将互素性改写为不整除，再用素数之间的整除判据排除相等。"

Statement (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : p.Coprime q := by
  Hint "若 p 整除素数 q，则 p = 1 或 p = q，都与前提冲突。"
  Hint (hidden := true) "hp.ne_one 排除第一种情况，hne 排除第二种。"
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  rcases (Nat.dvd_prime hq).mp hd with hone | same
  · exact hp.ne_one hone
  · exact hne same

Conclusion "后面讨论素因数表时，可以分别追踪不同的素数。"

/-- 对一个素数，互素等价于它不整除另一个数。 -/
TheoremDoc Nat.Prime.coprime_iff_not_dvd as "Nat.Prime.coprime_iff_not_dvd" in "素因数与整除"
NewTheorem Nat.Prime.coprime_iff_not_dvd
