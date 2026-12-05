import Game.Metadata
import OdysseyBits

open OdysseyBits

World "BinaryCoding"
Level 4
Title "从相等编码恢复其余位"
Introduction "工程师还需要恢复相等编码中的高位字段 n、m。最低位现在可能是任意布尔值，但它不会影响除以 2 所得到的自然数商。\n\n在编码等式两边应用除以 2 的函数，再使用添位后取商的定理。"

Statement (a b : Bool) (n m : ℕ) (h : Nat.bit a n=Nat.bit b m) : n=m := by
  Hint "用 `congrArg (fun j : ℕ => j/2) h` 取得商的等式。"
  Hint (hidden := true) "`simpa only [Nat.bit_div_two] using q`，其中 q 是商的等式。"
  have q := congrArg (fun j : ℕ => j/2) h
  simpa only [Nat.bit_div_two] using q

Conclusion "最低位与高位值都能从编码中恢复。前后两关分别给出了 `Nat.bit` 不会混淆其两个输入的理由。"

/-- 相等编码移去最低位后，高位部分仍相等。 -/
theorem OdysseyBinary.high (a b : Bool) (n m : ℕ) (h : Nat.bit a n=Nat.bit b m) : n=m :=
  MyGame.BinaryCoding.level4 a b n m h

/-- 相等编码移去最低位后，高位部分仍相等。 -/
TheoremDoc OdysseyBinary.high as "OdysseyBinary.high" in "二进制编码"
NewTheorem OdysseyBinary.high
