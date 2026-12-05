import Game.Metadata
import OdysseyBits

open OdysseyBits

World "BinaryCoding"
Level 6
Title "k 位记录的最大范围"
Introduction "档案员想知道任意固定长度的二进制记录需要多大的整数范围，而不可能枚举所有列表。\n\n对列表结构归纳。空列表解码为零；非空列表由最低位 b 与剩余高位 tail 组成。加回一个位时，新值至多是尾部解码值的两倍加一。"

Statement (bits : List Bool) : readBits bits < 2^bits.length := by
  Hint "对 bits 使用列表归纳。cons 分支对布尔位 b 分类，利用尾部的严格上界。"
  Hint (hidden := true) "用 `simp only [List.length_cons,readBits,Nat.bit_false_apply,Nat.bit_true_apply,pow_succ]` 展开，再用 `omega`。"
  induction bits with
  | nil => decide
  | cons b tail ih =>
    cases b <;> simp only [List.length_cons,readBits,Nat.bit_false_apply,Nat.bit_true_apply,pow_succ] <;> omega

Conclusion "长度 k 的位串总能解码到 0 至 2^k−1。这个统一上界联系了记录宽度与有限编码容量。"

/-- 附加位的值等于二倍高位加最低位。 -/
TheoremDoc Nat.bit_val as "Nat.bit_val" in "二进制编码"

/-- 给列表加一个表头使长度增加一。 -/
TheoremDoc List.length_cons as "List.length_cons" in "二进制编码"
NewTheorem Nat.bit_val List.length_cons
