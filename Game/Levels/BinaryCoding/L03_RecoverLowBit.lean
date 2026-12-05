import Game.Metadata
import OdysseyBits

open OdysseyBits

World "BinaryCoding"
Level 3
Title "从整数相等恢复最低位"
Introduction "两个带最低位的自然数相等，证明二者的最低位布尔值相等。\n\n相关练习：[读出奇数的最低位](../binarycoding/2)。"

Statement (a b : Bool) (n m : ℕ) (h : Nat.bit a n=Nat.bit b m) : a=b := by
  Hint "可以同时读取等式两边的第零个二进制位。输入 `have low := congrArg (fun k : ℕ => k.testBit 0) h`。"
  Hint (hidden := true) "也可比较除二余数，再分布尔值讨论。"
  have low := congrArg (fun k : ℕ => k.testBit 0) h
  Hint (strict := true) "Lean 会化简现有证据和目标，再比较两者；using 后放提供证据的那一项。输入 `simpa using {low}`。"
  simpa using low

Conclusion "只读一个位就足以区分奇偶信息。"

/-- 相等的二进制编码具有相同的最低位。 -/
theorem OdysseyBinary.low (a b : Bool) (n m : ℕ) (h : Nat.bit a n=Nat.bit b m) : a=b :=
  MyGame.BinaryCoding.level3 a b n m h

/-- 相等的二进制编码具有相同的最低位。 -/
TheoremDoc OdysseyBinary.low as "OdysseyBinary.low" in "二进制编码"

/-- 从带最低位的数中读取第零位会返回原来的布尔数。 -/
TheoremDoc Nat.testBit_bit_zero as "Nat.testBit_bit_zero" in "二进制编码"
NewTheorem OdysseyBinary.low Nat.testBit_bit_zero
