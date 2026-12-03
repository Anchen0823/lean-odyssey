import Game.Metadata
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite

World "PrimeFactors"
Level 4
Title "读出因数表的成员"
Introduction "把一张含重复元素的素因数表翻译成关于单个素数的两个命题。"

Statement (n p : ℕ) (hn : n ≠ 0) : p ∈ n.primeFactorsList ↔ p.Prime ∧ p ∣ n := by
  Hint "先从表中读出素性，再检验整除；反向利用素数在表中的判据。"
  Hint (hidden := true) "反向可先拆出 hp 和 hd，再用 Nat.mem_primeFactorsList_iff_dvd。"
  constructor
  · intro h
    exact ⟨Nat.prime_of_mem_primeFactorsList h, Nat.dvd_of_mem_primeFactorsList h⟩
  · rintro ⟨hp, hd⟩
    exact (Nat.mem_primeFactorsList_iff_dvd hn hp).mpr hd

Conclusion "成员关系给出某个素数是否出现，重复次数则包含更多信息。"

/-- 对非零数，一个素数在因数表中出现当且仅当它整除原数。 -/
TheoremDoc Nat.mem_primeFactorsList_iff_dvd as "Nat.mem_primeFactorsList_iff_dvd" in "素因数与整除"

/-- 按非降次序记录每个素因数，保留重数。 -/
DefinitionDoc Nat.primeFactorsList as "Nat.primeFactorsList" in "自然数与整除"
NewDefinition Nat.primeFactorsList

/-- 表中每一项都是素数。 -/
TheoremDoc Nat.prime_of_mem_primeFactorsList as "Nat.prime_of_mem_primeFactorsList" in "素因数与整除"

/-- 表中每一项都整除原自然数。 -/
TheoremDoc Nat.dvd_of_mem_primeFactorsList as "Nat.dvd_of_mem_primeFactorsList" in "素因数与整除"

/-- 引入一个前提并立即用给定模式拆解它。 -/
TacticDoc rintro
NewTheorem Nat.mem_primeFactorsList_iff_dvd Nat.prime_of_mem_primeFactorsList Nat.dvd_of_mem_primeFactorsList
NewTactic rintro
