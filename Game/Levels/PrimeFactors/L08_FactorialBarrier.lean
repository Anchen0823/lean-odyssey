import Game.Metadata
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite

World "PrimeFactors"
Level 8
Title "挑战：阶乘加一排除旧素数"
Introduction "矿洞保存了所有不超过 n 的素数档案。现在出现一个素数 p，它整除 n! + 1。档案员要求你判断它是否可能仍在原来的范围内。\n\n这是独立挑战。利用题面给出的素性与整除条件，证明 n < p。"

Statement (n p : ℕ) (hp : p.Prime) (hd : p ∣ n.factorial + 1) : n < p := by
  by_contra h
  have small : p ≤ n := by omega
  have old := Nat.dvd_factorial hp.pos small
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right old).mpr hd)

Conclusion "如果 p ≤ n，它也整除 n!，便会同时整除两个相邻整数，从而整除 1。这与素性矛盾；阶乘加一将所有旧素数排除在外。"

/-- 不超过 n 的正整数都整除 n!。 -/
TheoremDoc Nat.dvd_factorial as "Nat.dvd_factorial" in "素因数与整除"

/-- 已知整除一个加数，可以在整除总和与整除另一加数之间转换。 -/
TheoremDoc Nat.dvd_add_iff_right as "Nat.dvd_add_iff_right" in "素因数与整除"
NewTheorem Nat.dvd_factorial Nat.dvd_add_iff_right
