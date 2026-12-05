import Game.Metadata
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

World "ModelCounts"
Level 7
Title "第二步选择数依赖第一步"
Introduction "迷宫的不同区域提供不同数量的通行证。选定区域 i 后，才能知道第二步有 `size i` 种编号，不能直接套用一个固定乘积。\n\n`Σ i : Fin n, Fin (size i)` 是依赖对类型，第二个分量的类型随第一个分量而变化。按区域分别计算基数，再求和。"

Statement (n : ℕ) (size : Fin n → ℕ) : Fintype.card (Σ i : Fin n, Fin (size i)) = ∑ i, size i := by
  Hint "查看依赖对的基数公式 `Fintype.card_sigma`。"
  Hint (hidden := true) "`simp` 将每个 `Fin (size i)` 的基数化为 size i。"
  simp

Conclusion "当第二步的选择数随第一步变化时，应对各个纤维的基数求和。乘法原理是所有纤维大小相同的特殊情况。"

/-- 每个首字段的后续选择数可以不同，所有分支相加。 -/
TheoremDoc Fintype.card_sigma as "Fintype.card_sigma" in "有限计数"
NewTheorem Fintype.card_sigma
