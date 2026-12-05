import Game.Metadata
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Basic

World "CosetIndex"
Level 7
Title "只有一个陪集会发生什么"
Introduction "如果每个陪集都等于单位元的陪集，证明 H 包含整个群。\n\n相关练习：[从嵌套关系推出阶的整除](../cosetindex/6)。"

Statement {G : Type*} [Group G] (H : Subgroup G) (collapse : ∀ x : G, ((1:G) : G ⧸ H)=(x : G ⧸ H)) : H=⊤ := by
  Hint "要证等于顶子群，只需证明每个 x 属于 H。输入 `apply top_unique`。"
  Hint (hidden := true) "比较一和 x 的左陪集。"
  apply top_unique
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro x _`。"
  intro x _
  Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have hx := QuotientGroup.eq.mp (collapse {x})`。"
  have hx := QuotientGroup.eq.mp (collapse x)
  Hint (strict := true) "Lean 会化简现有证据和目标，再比较两者；using 后放提供证据的那一项。输入 `simpa using {hx}`。"
  simpa using hx

Conclusion "陪集划分坍缩为一块时，子群就是整个环境群。"

/-- 若顶元素也小于等于给定元素，则后者等于顶元素。 -/
TheoremDoc top_unique as "top_unique" in "群作用与指数"
NewTheorem top_unique
