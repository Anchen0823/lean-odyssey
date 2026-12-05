import Game.Metadata
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite

World "PrimeFactors"
Level 3
Title "不同素数没有非平凡公因子"
Introduction "档案员希望将两种不同素数对应的包装规格分别处理，因此需要核验 p 与 q 互素。\n\n对素数 p，互素性可以转化为 p 不整除 q。假设 p ∣ q 后，利用 q 的素性得到两个可能的等式，再分别与已知条件比较。"

Statement (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : p.Coprime q := by
  Hint "先用 `apply hp.coprime_iff_not_dvd.mpr`，将目标变为不整除，再引入整除假设。"
  Hint (hidden := true) "用 `rcases (Nat.dvd_prime hq).mp hd with hone | same`；两支分别由 `hp.ne_one` 和 hne 排除。"
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  rcases (Nat.dvd_prime hq).mp hd with hone | same
  · exact hp.ne_one hone
  · exact hne same

Conclusion "不同素数必互素：p 不可能为 1，也不可能等于 q。这为按不同素数分别追踪因数提供了依据。"

/-- 对一个素数，互素等价于它不整除另一个数。 -/
TheoremDoc Nat.Prime.coprime_iff_not_dvd as "Nat.Prime.coprime_iff_not_dvd" in "素因数与整除"
NewTheorem Nat.Prime.coprime_iff_not_dvd
