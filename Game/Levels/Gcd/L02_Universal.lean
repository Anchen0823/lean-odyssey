import Game.Metadata
import Mathlib.Data.Nat.GCD.Basic

World "Gcd"
Level 2
Title "读出“最大”的含义"
Introduction "管理员想核验一个任意的包装规格 d 是否可行。他既可以分别检查两批物资，也可以只检查它是否整除最大公约数。\n\n这关证明两种检查等价。注意最大公约数的「最大」不仅指通常的大小，更体现在所有公因数都整除它。"

Statement (d a b : Nat) : d ∣ Nat.gcd a b ↔ d ∣ a ∧ d ∣ b := by
  Hint "先拆 ↔。正向利用 gcd 整除 a、b，再分别传递整除；反向利用任意公因数整除 gcd 的性质。"
  Hint (hidden := true) "正向用 `Nat.dvd_trans` 串联整除证明；反向可将两份整除证明交给 `Nat.dvd_gcd`。"
  constructor
  · intro h
    exact ⟨Nat.dvd_trans h (Nat.gcd_dvd_left a b), Nat.dvd_trans h (Nat.gcd_dvd_right a b)⟩
  · intro h
    exact Nat.dvd_gcd h.1 h.2

Conclusion "你得到 gcd 的整除刻画。后续证明 gcd 相等时，可以用这个刻画比较两组输入的全部公因数。"

/-- 同一个数整除两项时也整除它们的最大公约数。 -/
TheoremDoc Nat.dvd_gcd as "Nat.dvd_gcd" in "自然数与整除"
/-- 将两段自然数整除关系相接。 -/
TheoremDoc Nat.dvd_trans as "Nat.dvd_trans" in "自然数与整除"
NewTheorem Nat.dvd_gcd Nat.dvd_trans
