import Game.Metadata
import Mathlib.Data.Nat.GCD.Basic

World "Gcd"
Level 7
Title "互素只允许公因数一"
Introduction "用互素条件压缩公因数的可选范围。\n\n相关练习：[给一个输入加上整倍数](../gcd/6)。"

Statement (a b d : Nat) (hab : Nat.Coprime a b) (ha : d ∣ a) (hb : d ∣ b) : d = 1 := by
  Hint "先得出 d ∣ gcd a b，再把最大公约数换成一。输入 `have hd := Nat.dvd_gcd ha hb`。"
  Hint (hidden := true) "Nat.dvd_one.mp 将最后的整除变成等式。"
  have hd := Nat.dvd_gcd ha hb
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [Nat.coprime_iff_gcd_eq_one.mp hab] at {hd}`。"
  rw [Nat.coprime_iff_gcd_eq_one.mp hab] at hd
  Hint (strict := true) "这条等价式从左往右使用。.mp 后面的证据要与等价式的左边匹配。输入 `exact Nat.dvd_one.mp {hd}`。"
  exact Nat.dvd_one.mp hd

Conclusion "互素使每个公共整除约束都退化为整除一。"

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
