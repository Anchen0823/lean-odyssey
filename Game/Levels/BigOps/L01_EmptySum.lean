import Game.Metadata
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

World "BigOps"
Level 1
Title "没有项时的和"
Introduction "补给站准备统计各艘船的货物数量。第一份清单里还没有船，账目应该从多少开始？\n\n符号 `∑ i ∈ s, f i` 表示把 s 中每个指标 i 对应的 f i 加起来。空集合没有加数，按定义空和是加法单位元 0。"

Statement (f : Nat → Nat) : (∑ i ∈ (∅ : Finset Nat), f i) = 0 := by
  Hint "这里没有任何 i 能取值，目标不需要使用 f 的具体信息。"
  Hint (hidden := true) "输入 `simp`，让 Lean 使用空集合求和的化简规则。"
  simp

Conclusion "空和的初始值是 0，不会改变后来加入的任何一项。这是有限求和递推的基例。"
