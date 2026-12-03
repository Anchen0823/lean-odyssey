import Game.Metadata
import Mathlib.Data.Nat.GCD.Basic

World "Gcd"
Level 2
Title "读出“最大”的含义"
Introduction "用整除次序说明所有公因数如何通过最大公约数比较。"

Statement (d a b : Nat) : d ∣ Nat.gcd a b ↔ d ∣ a ∧ d ∣ b := by
  Hint "从左到右可以串起两段整除；从右到左使用公因数的普遍性质。"
  Hint (hidden := true) "Nat.dvd_gcd 接受 d∣a 与 d∣b；另一方向用 Nat.dvd_trans。"
  constructor
  · intro h
    exact ⟨Nat.dvd_trans h (Nat.gcd_dvd_left a b), Nat.dvd_trans h (Nat.gcd_dvd_right a b)⟩
  · intro h
    exact Nat.dvd_gcd h.1 h.2

Conclusion "判断 d 是否整除 gcd 等价于同时检查两个输入。"

/-- 同一个数整除两项时也整除它们的最大公约数。 -/
TheoremDoc Nat.dvd_gcd as "Nat.dvd_gcd" in "自然数与整除"
/-- 将两段自然数整除关系相接。 -/
TheoremDoc Nat.dvd_trans as "Nat.dvd_trans" in "自然数与整除"
NewTheorem Nat.dvd_gcd Nat.dvd_trans
