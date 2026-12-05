import Game.Metadata
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

World "ModelCounts"
Level 3
Title "允许某一字段为空"
Introduction "档案员新增了一种记录格式：第一字段可以填写 m 种编号中的一个，也可以留空；第二字段必须填写 n 种编号中的一个。\n\n`Option (Fin m)` 的 `none` 是独立的缺失状态，`some i` 则表示已填写编号。先计算可选字段的基数，再使用乘法原理。"

Statement (m n : ℕ) : Fintype.card (Option (Fin m) × Fin n) = m*n+n := by
  Hint "第一字段的选项数是 m+1，而不是 m。展开与第二字段的乘积。"
  Hint (hidden := true) "用 `simp [add_mul]`。"
  simp [add_mul]

Conclusion "完整记录有 (m+1)n 种，其中 mn 种填了第一字段，另外 n 种留空。是否缺失本身也是可编码的信息。"
