import Game.Metadata
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

World "ModelCounts"
Level 3
Title "允许某一字段为空"
Introduction "一个字段可以缺失，另一个字段必须填写。计算所有记录数。\n\n相关练习：[区分两类互斥的标签](../modelcounts/2)。"

Statement (m n : ℕ) : Fintype.card (Option (Fin m) × Fin n) = m*n+n := by
  Hint "可选字段的选项比原表多一个。输入 `simp [add_mul]`。"
  Hint (hidden := true) "先按乘积计数，再展开 (m+1)*n。"
  simp [add_mul]

Conclusion "缺失是一个可观测的独立选项。"
