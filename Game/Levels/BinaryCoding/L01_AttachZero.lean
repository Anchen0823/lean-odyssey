import Game.Metadata
import OdysseyBits

open OdysseyBits

World "BinaryCoding"
Level 1
Title "在低位加零"
Introduction "王国通信站开始用二进制传输里程记录。`Nat.bit b n` 表示在自然数 n 的二进制表示末尾添上最低位 b，其中 false 表示 0，true 表示 1。\n\n先核验添零的情况：原有各位的位权变为两倍，新添的最低位不增加数值。"

Statement (n : ℕ) : Nat.bit false n=2*n := by
  Hint "展开 `Nat.bit false n`，比较它与 2*n。"
  Hint (hidden := true) "尝试 `rfl`，或者查看 `Nat.bit_false_apply`。"
  rfl

Conclusion "`Nat.bit false n` 按定义就是 2*n。这个结论也适用于 n=0，并不需要假设高位记录非空。"

/-- 将零位附在低端等于把原数乘以二。 -/
TheoremDoc Nat.bit_false_apply as "Nat.bit_false_apply" in "二进制编码"
NewTheorem Nat.bit_false_apply

/-- 在高位代表的自然数上附加一个最低位。 -/
DefinitionDoc Nat.bit as "Nat.bit" in "二进制编码"
NewDefinition Nat.bit
