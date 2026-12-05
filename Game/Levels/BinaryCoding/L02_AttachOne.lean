import Game.Metadata
import OdysseyBits

open OdysseyBits

World "BinaryCoding"
Level 2
Title "读出奇数的最低位"
Introduction "通信站换用最低位为 1 的记录。接收端希望同时恢复新添的位和原来的高位数值。\n\n除以 2 得到高位的商，模 2 的余数则对应最低位。目标是两个等式的合取，需要分别提供证据。"

Statement (n : ℕ) : Nat.bit true n % 2=1 ∧ Nat.bit true n/2=n := by
  Hint "用 `Nat.bit_mod_two` 核验余数，用 `Nat.bit_div_two` 核验商。"
  Hint (hidden := true) "`exact ⟨Nat.bit_mod_two true n,Nat.bit_div_two true n⟩`。"
  exact ⟨Nat.bit_mod_two true n,Nat.bit_div_two true n⟩

Conclusion "商与余数共同描述一次二进制拆解：添一得到奇数，取余读出 1，取商恢复 n。"

/-- 附上一位后除以二的余数就是该位。 -/
TheoremDoc Nat.bit_mod_two as "Nat.bit_mod_two" in "二进制编码"

/-- 除以二恢复原来的高位。 -/
TheoremDoc Nat.bit_div_two as "Nat.bit_div_two" in "二进制编码"

/-- 附加一位真等于二倍原数再加一。 -/
TheoremDoc Nat.bit_true_apply as "Nat.bit_true_apply" in "二进制编码"
NewTheorem Nat.bit_mod_two Nat.bit_div_two Nat.bit_true_apply
