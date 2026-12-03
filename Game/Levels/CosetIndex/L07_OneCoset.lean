import Game.Metadata
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Basic

World "CosetIndex"
Level 7
Title "只有一个陪集会发生什么"
Introduction "如果每个陪集都等于单位元的陪集，证明 H 包含整个群。"

Statement {G : Type*} [Group G] (H : Subgroup G) (collapse : ∀ x : G, ((1:G) : G ⧸ H)=(x : G ⧸ H)) : H=⊤ := by
  Hint "要证等于顶子群，只需证明每个 x 属于 H。"
  Hint (hidden := true) "比较一和 x 的左陪集。"
  apply top_unique
  intro x _
  have hx := QuotientGroup.eq.mp (collapse x)
  simpa using hx

Conclusion "陪集划分坍缩为一块时，子群就是整个环境群。"

/-- 若顶元素也小于等于给定元素，则后者等于顶元素。 -/
TheoremDoc top_unique as "top_unique" in "群作用与指数"
NewTheorem top_unique
