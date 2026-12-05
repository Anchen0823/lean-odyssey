import Game.Metadata
import Mathlib.Data.Finset.Basic

World "Finset"
Level 1
Title "集合里的一个数"
Introduction "群岛的物资管理员给你一份货单 `s : Finset ℕ`，每件货物都用自然数编号。`ha : a ∈ s` 表示编号 a 已登记。\n\n要核实这件货物是否在清单上，看看现有记录是否足够。"

Statement (s : Finset ℕ) (a : ℕ) (ha : a ∈ s) : a ∈ s := by
  Hint "比较目标和 ha 的完整类型。还需要额外计算吗？"
  Hint (hidden := true) "用 `exact ha` 提交已有的成员证明。"
  exact ha

Conclusion "货物核验完毕。成员关系本身也是命题，已经拥有的成员证明可以直接使用。"

NewDefinition Finset
