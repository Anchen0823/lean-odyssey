import Game.Metadata
import Mathlib.Data.Nat.GCD.Basic

World "Gcd"
Level 7
Title "互素只允许公因数一"
Introduction "两批物资的数量 a、b 已被认定互素。档案员收到一份声称 d 是公共包装规格的记录，需要确定 d 的值。\n\n`Nat.Coprime a b` 表示最大公约数为 1。先证明 d 整除 gcd，再利用互素假设将这个 gcd 改写为 1。"

Statement (a b d : Nat) (hab : Nat.Coprime a b) (ha : d ∣ a) (hb : d ∣ b) : d = 1 := by
  Hint "用 `have hd := Nat.dvd_gcd ha hb` 取得公共因数整除 gcd 的证明。"
  Hint (hidden := true) "用 `rw [Nat.coprime_iff_gcd_eq_one.mp hab] at hd` 将 hd 改写，再用 `Nat.dvd_one.mp hd` 得出等式。"
  have hd := Nat.dvd_gcd ha hb
  rw [Nat.coprime_iff_gcd_eq_one.mp hab] at hd
  exact Nat.dvd_one.mp hd

Conclusion "互素的两个自然数没有大于 1 的公因数。通过最大公约数的刻画，你可以将互素性用于任意公共整除条件，而不仅仅是计算 gcd。"

/-- 互素表示最大公约数等于一。 -/
TheoremDoc Nat.coprime_iff_gcd_eq_one as "Nat.coprime_iff_gcd_eq_one" in "自然数与整除"
/-- 自然数整除一当且仅当该数等于一。 -/
TheoremDoc Nat.dvd_one as "Nat.dvd_one" in "自然数与整除"

/-- Nat.Coprime a b 表示 a 与 b 的最大公约数为一。 -/
DefinitionDoc Nat.Coprime as "Nat.Coprime" in "自然数与整除"
NewDefinition Nat.Coprime

/-- 交换两个数的位置保留互素条件。 -/
TheoremDoc Nat.Coprime.symm as "Nat.Coprime.symm" in "自然数与整除"
NewTheorem Nat.coprime_iff_gcd_eq_one Nat.dvd_one Nat.Coprime.symm
