import Game.Metadata
import OdysseyBits

open OdysseyBits

World "BinaryCoding"
Level 7
Title "拼接两个低位优先字段"
Introduction "计算拼接低位串和高位串的值，说明高字段必须乘上哪个位权。\n\n相关练习：[k 位记录的最大范围](../binarycoding/6)。"

Statement (low high : List Bool) : readBits (low++high)=readBits low+2^low.length*readBits high := by
  Hint "对低位字段归纳，高位字段保持不动。输入 `induction low`。"
  Hint (hidden := true) "加回一位时，高字段的位权也要乘二。"
  induction low with
  | nil =>
    Hint (strict := true) "化简会使用已有的规则。方括号可以补充本题要展开的定义或手里的假设。输入 `simp [readBits]`。"
    simp [readBits]
  | cons b tail ih =>
    Hint (strict := true) "化简会使用已有的规则。方括号可以补充本题要展开的定义或手里的假设。输入 `simp only [List.cons_append,readBits,Nat.bit_val,List.length_cons,pow_succ,{ih}]`。"
    simp only [List.cons_append,readBits,Nat.bit_val,List.length_cons,pow_succ,ih]
    Hint (strict := true) "把两边的多项式整理到同一种形式，比较对应的系数。输入 `ring`。"
    ring

Conclusion "这给出了把多个固定宽度字段组合为一条记录的公式。"

/-- 在拼接时保留左侧列表的第一个元素。 -/
TheoremDoc List.cons_append as "List.cons_append" in "二进制编码"
NewTheorem List.cons_append
