import Game.Metadata
import OdysseyBits

open OdysseyBits

World "BinaryCoding"
Level 1
Title "在低位加零"
Introduction "给非空高位记录的值 n 添一个最低位零，说明数值怎样改变。\n\n相关练习：[倍数带来了见证](../natural/8)、[将字符串视作位置函数](../modelcounts/4)。"

Statement (n : ℕ) : Nat.bit false n=2*n := by
  Hint "低位放零相当于将旧的所有位左移一位。输入 `rfl`。"
  Hint (hidden := true) "查看 Nat.bit_false_apply。"
  rfl

Conclusion "此前的二进制位都移到二倍的位权上。"

/-- 将零位附在低端等于把原数乘以二。 -/
TheoremDoc Nat.bit_false_apply as "Nat.bit_false_apply" in "二进制编码"
NewTheorem Nat.bit_false_apply

/-- 在高位代表的自然数上附加一个最低位。 -/
DefinitionDoc Nat.bit as "Nat.bit" in "算法与编码"
NewDefinition Nat.bit
