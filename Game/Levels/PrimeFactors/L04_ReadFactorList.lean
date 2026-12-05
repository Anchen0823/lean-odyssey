import Game.Metadata
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite

World "PrimeFactors"
Level 4
Title "读出因数表的成员"
Introduction "矿洞不再只记录某个数有哪些素因子，还要保留每个因子出现多少次。Lean 使用 `n.primeFactorsList` 表示带重复项的素因数列表。\n\n本关只核验某个 p 是否在列表中。正向同时得到 p 的素性与整除性；反向则需要非零条件 hn。"

Statement (n p : ℕ) (hn : n ≠ 0) : p ∈ n.primeFactorsList ↔ p.Prime ∧ p ∣ n := by
  Hint "拆开 ↔。正向从列表成员分别获得素性和整除性；反向把合取拆为 hp、hd。"
  Hint (hidden := true) "正向使用 `Nat.prime_of_mem_primeFactorsList` 与 `Nat.dvd_of_mem_primeFactorsList`；反向用 `(Nat.mem_primeFactorsList_iff_dvd hn hp).mpr hd`。"
  constructor
  · intro h
    exact ⟨Nat.prime_of_mem_primeFactorsList h, Nat.dvd_of_mem_primeFactorsList h⟩
  · rintro ⟨hp, hd⟩
    exact (Nat.mem_primeFactorsList_iff_dvd hn hp).mpr hd

Conclusion "列表成员关系只能说明素因子出现过，不能说明出现次数。这个区别对下一关从因数表恢复原数十分重要。"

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
