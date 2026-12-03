import Game.Metadata
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite

World "PrimeFactors"
Level 4
Title "读出因数表的成员"
Introduction "把一张含重复元素的素因数表翻译成关于单个素数的两个命题。\n\n`rintro ⟨h₁, h₂⟩` 在引入前提时直接拆开一对证据。它合并了 `intro h` 和 `rcases h with ⟨h₁, h₂⟩` 两个熟悉的步骤。\n\n相关练习：[不同素数没有非平凡公因子](../primefactors/3)。"

Statement (n p : ℕ) (hn : n ≠ 0) : p ∈ n.primeFactorsList ↔ p.Prime ∧ p ∣ n := by
  Hint "先从表中读出素性，再检验整除；反向利用素数在表中的判据。输入 `constructor`。"
  Hint (hidden := true) "反向可先拆出 hp 和 hd，再用 Nat.mem_primeFactorsList_iff_dvd。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h`。"
    intro h
    Hint (strict := true) "这一步可用 `Nat.prime_of_mem_primeFactorsList`。表中每一项都是素数。"
    Hint (strict := true) (hidden := true) "输入 `exact ⟨Nat.prime_of_mem_primeFactorsList {h}, Nat.dvd_of_mem_primeFactorsList {h}⟩`。"
    exact ⟨Nat.prime_of_mem_primeFactorsList h, Nat.dvd_of_mem_primeFactorsList h⟩
  ·
    Hint (strict := true) "先收下前提，再按模式拆出里面的证据。新取出的名字会出现在左栏。输入 `rintro ⟨hp, hd⟩`。"
    rintro ⟨hp, hd⟩
    Hint (strict := true) "这一步可用 `Nat.mem_primeFactorsList_iff_dvd`。对非零数，一个素数在因数表中出现当且仅当它整除原数。"
    Hint (strict := true) (hidden := true) "输入 `exact (Nat.mem_primeFactorsList_iff_dvd hn {hp}).mpr {hd}`。"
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
