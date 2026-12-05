import Game.Metadata
import OdysseyBits

open OdysseyBits

World "BinaryCoding"
Level 8
Title "挑战：恢复自然数的标准位表示"
Introduction "通信站已经写好解码器，准备验证它与标准库自然数编码 `n.bits` 的往返行为。\n\n这是独立挑战。请证明对任意自然数 n，先转换成标准二进制位串再解码，必然得到原数。"

Statement (n : ℕ) : readBits n.bits=n := by
  induction n using Nat.binaryRec' with
  | zero => simp [readBits]
  | bit b n canonical ih => rw [Nat.bits_append_bit n b canonical,readBits,ih]

Conclusion "二进制归纳将自然数分成零和追加一位的情形，并维护标准位表示的条件。往返证明说明解码器符合编码规格，而不仅是几个测试用例正确。"

/-- 自然数的低位优先规范二进制表示。 -/
DefinitionDoc Nat.bits as "Nat.bits" in "二进制编码"

/-- 使用零和规范的二进制位分支进行递归证明。 -/
DefinitionDoc Nat.binaryRec' as "Nat.binaryRec'" in "二进制编码"

/-- 在规范前提下读取附位数的二进制列表。 -/
TheoremDoc Nat.bits_append_bit as "Nat.bits_append_bit" in "二进制编码"
NewDefinition Nat.bits Nat.binaryRec'
NewTheorem Nat.bits_append_bit
