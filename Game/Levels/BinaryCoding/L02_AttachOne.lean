import Game.Metadata
import OdysseyBits

open OdysseyBits

World "BinaryCoding"
Level 2
Title "读出奇数的最低位"
Introduction "在低位附加一后证明数值除以二余一，商恰好还原原数。\n\n相关练习：[在低位加零](../binarycoding/1)。"

Statement (n : ℕ) : Nat.bit true n % 2=1 ∧ Nat.bit true n/2=n := by
  Hint "用除二的商和余数分别观察高位和最低位。"
  Hint (hidden := true) "bit_mod_two 与 bit_div_two 将两者分离。 输入 `exact ⟨Nat.bit_mod_two true n,Nat.bit_div_two true n⟩`。"
  exact ⟨Nat.bit_mod_two true n,Nat.bit_div_two true n⟩

Conclusion "除法与取余一起才能无损恢复所有字段。"

/-- 附上一位后除以二的余数就是该位。 -/
TheoremDoc Nat.bit_mod_two as "Nat.bit_mod_two" in "二进制编码"

/-- 除以二恢复原来的高位。 -/
TheoremDoc Nat.bit_div_two as "Nat.bit_div_two" in "二进制编码"

/-- 附加一位真等于二倍原数再加一。 -/
TheoremDoc Nat.bit_true_apply as "Nat.bit_true_apply" in "二进制编码"
NewTheorem Nat.bit_mod_two Nat.bit_div_two Nat.bit_true_apply
