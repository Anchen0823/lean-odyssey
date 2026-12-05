import Game.Metadata
import OdysseyBits

open OdysseyBits

World "BinaryCoding"
Level 3
Title "从整数相等恢复最低位"
Introduction "接收端收到两个编码相等的证明，但编码的最低位分别记为 a、b。工程师想确认是否可能在最低位不同的情况下得到同一个数。\n\n`testBit 0` 读取自然数的第零位，也就是最低位。对等式两边应用同一个读取函数，就能比较布尔值。"

Statement (a b : Bool) (n m : ℕ) (h : Nat.bit a n=Nat.bit b m) : a=b := by
  Hint "用 `congrArg (fun k : ℕ => k.testBit 0) h` 得到最低位读取结果相等。"
  Hint (hidden := true) "把这个事实命名为 low，再用 `simpa using low`。"
  have low := congrArg (fun k : ℕ => k.testBit 0) h
  simpa using low

Conclusion "相等的编码一定具有相同的最低位。`congrArg` 不仅能搬运算术等式，也能将数值等式转换成字段读取的等式。"

/-- 相等的二进制编码具有相同的最低位。 -/
theorem OdysseyBinary.low (a b : Bool) (n m : ℕ) (h : Nat.bit a n=Nat.bit b m) : a=b :=
  MyGame.BinaryCoding.level3 a b n m h

/-- 相等的二进制编码具有相同的最低位。 -/
TheoremDoc OdysseyBinary.low as "OdysseyBinary.low" in "二进制编码"

/-- 从带最低位的数中读取第零位会返回原来的布尔数。 -/
TheoremDoc Nat.testBit_bit_zero as "Nat.testBit_bit_zero" in "二进制编码"
NewTheorem OdysseyBinary.low Nat.testBit_bit_zero
