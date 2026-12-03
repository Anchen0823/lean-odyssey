import Game.Metadata
import OdysseyBits

open OdysseyBits

World "BinaryCoding"
Level 8
Title "挑战：恢复自然数的标准位表示"
Introduction "用标准库把自然数转成低位优先的位串，证明解码总能还原原始自然数。\n\n先编码再解码，最终比较的是还原出的自然数与输入；注意位串从哪一端开始读取。 需要回看相关练习时，可打开[拼接两个低位优先字段](../binarycoding/7)。"

Statement (n : ℕ) : readBits n.bits=n := by
  induction n using Nat.binaryRec' with
  | zero => simp [readBits]
  | bit b n canonical ih => rw [Nat.bits_append_bit n b canonical,readBits,ih]

Conclusion "二进制归纳自然处理零的规范表示，以及一般的追加位步骤。"

/-- 自然数的低位优先规范二进制表示。 -/
DefinitionDoc Nat.bits as "Nat.bits" in "算法与编码"

/-- 使用零和规范的二进制位分支进行递归证明。 -/
DefinitionDoc Nat.binaryRec' as "Nat.binaryRec'" in "算法与编码"

/-- 在规范前提下读取附位数的二进制列表。 -/
TheoremDoc Nat.bits_append_bit as "Nat.bits_append_bit" in "二进制编码"
NewDefinition Nat.bits Nat.binaryRec'
NewTheorem Nat.bits_append_bit
