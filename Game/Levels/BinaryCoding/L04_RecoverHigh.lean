import Game.Metadata
import OdysseyBits

open OdysseyBits

World "BinaryCoding"
Level 4
Title "从相等编码恢复其余位"
Introduction "即使最低位的记号不同，只要两个编码相等，就能恢复高位所表示的自然数相等。\n\n相关练习：[从整数相等恢复最低位](../binarycoding/3)。"

Statement (a b : Bool) (n m : ℕ) (h : Nat.bit a n=Nat.bit b m) : n=m := by
  Hint "在等式两侧取除二的商。输入 `have q := congrArg (fun j : ℕ => j/2) h`。"
  Hint (hidden := true) "Nat.bit_div_two 正好撤销最低位的附加。"
  have q := congrArg (fun j : ℕ => j/2) h
  Hint (strict := true) "这一步可用 `Nat.bit_div_two`。除以二恢复原来的高位。输入 `simpa only [Nat.bit_div_two] using {q}`。"
  simpa only [Nat.bit_div_two] using q

Conclusion "由一个编码值可以同时恢复剩余记录的数值。"

/-- 相等编码移去最低位后，高位部分仍相等。 -/
theorem OdysseyBinary.high (a b : Bool) (n m : ℕ) (h : Nat.bit a n=Nat.bit b m) : n=m :=
  MyGame.BinaryCoding.level4 a b n m h

/-- 相等编码移去最低位后，高位部分仍相等。 -/
TheoremDoc OdysseyBinary.high as "OdysseyBinary.high" in "二进制编码"
NewTheorem OdysseyBinary.high
