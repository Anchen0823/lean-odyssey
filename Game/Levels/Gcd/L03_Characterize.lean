import Game.Metadata
import Mathlib.Data.Nat.GCD.Basic

World "Gcd"
Level 3
Title "怎样证明候选数就是 gcd"
Introduction "用整除的反对称性确认一个候选公因数。\n\n相关练习：[读出“最大”的含义](../gcd/2)。"

Statement (a b d : Nat) (ha : d ∣ a) (hb : d ∣ b) (greatest : ∀ c, c ∣ a → c ∣ b → c ∣ d) : d = Nat.gcd a b := by
  Hint "要证明两个自然数相等，可以证明两者互相整除。"
  Hint (hidden := true) "在 greatest 中把 c 选成 Nat.gcd a b。 输入 `exact Nat.dvd_antisymm (Nat.dvd_gcd ha hb) (greatest _ (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))`。"
  exact Nat.dvd_antisymm (Nat.dvd_gcd ha hb) (greatest _ (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))

Conclusion "这个刻画也适用于两个输入都是零的边界情况。"
