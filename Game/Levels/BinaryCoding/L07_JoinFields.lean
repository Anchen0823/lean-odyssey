import Game.Metadata
import OdysseyBits

open OdysseyBits

World "BinaryCoding"
Level 7
Title "拼接两个低位优先字段"
Introduction "通信站准备将两个字段合并传输。low 占据低位，high 紧接在它后面。接收端需要知道整条记录的数值如何由两段字段的值计算。\n\n`low++high` 表示列表拼接。高位字段必须整体乘上 2^low.length，因为低位字段占据了这么多二进制位置。"

Statement (low high : List Bool) : readBits (low++high)=readBits low+2^low.length*readBits high := by
  Hint "对 low 归纳，将 high 保持不变。空列表是边界情形。"
  Hint (hidden := true) "cons 分支展开 `List.cons_append`、`readBits`、`Nat.bit_val`、`List.length_cons`、`pow_succ` 和 ih，再用 `ring`。"
  induction low with
  | nil => simp [readBits]
  | cons b tail ih =>
    simp only [List.cons_append,readBits,Nat.bit_val,List.length_cons,pow_succ,ih]
    ring

Conclusion "拼接后的数值等于低字段的值，加上按低字段宽度移动后的高字段值。这是设计固定宽度通信协议时常用的组合公式。"

/-- 在拼接时保留左侧列表的第一个元素。 -/
TheoremDoc List.cons_append as "List.cons_append" in "二进制编码"
NewTheorem List.cons_append
