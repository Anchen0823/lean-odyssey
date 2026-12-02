import Game.Metadata
import OdysseyBits

open OdysseyBits

World "BinaryCoding"
Level 6
Title "k 位记录的最大范围"
Introduction "证明任意布尔列表解码后的值都严格小于二的列表长度次幂。"

Statement (bits : List Bool) : readBits bits < 2^bits.length := by
  Hint "去掉列表头后，剩下的是一条短一位的记录。"
  Hint (hidden := true) "重新加回最低位至多得到两倍尾部值加一。"
  induction bits with
  | nil => decide
  | cons b tail ih =>
    cases b <;> simp only [List.length_cons,readBits,Nat.bit_false_apply,Nat.bit_true_apply,pow_succ] <;> omega

Conclusion "固定宽度提供统一的容量上界。"

/-- 附加位的值等于二倍高位加最低位。 -/
TheoremDoc Nat.bit_val as "Nat.bit_val" in "二进制编码"

/-- 给列表加一个表头使长度增加一。 -/
TheoremDoc List.length_cons as "List.length_cons" in "二进制编码"
NewTheorem Nat.bit_val List.length_cons
