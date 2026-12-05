import Game.Metadata
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Basic

World "CosetIndex"
Level 7
Title "只有一个陪集会发生什么"
Introduction "档案员发现，所有群元素所代表的陪集都与单位元的陪集相同。也就是说，不管使用哪个代表元，分类系统都只返回同一个标签。\n\n要证明 H=⊤，需要证明整个环境群中的每个元素都属于 H。将单位元和任意 x 的陪集等式转为子群成员关系，就能获得这样的证明。"

Statement {G : Type*} [Group G] (H : Subgroup G) (collapse : ∀ x : G, ((1:G) : G ⧸ H)=(x : G ⧸ H)) : H=⊤ := by
  Hint "用 `apply top_unique`，引入任意 x 及其顶子群成员证明。"
  Hint (hidden := true) "`have hx := QuotientGroup.eq.mp (collapse x)`，再用 `simpa using hx`。"
  apply top_unique
  intro x _
  have hx := QuotientGroup.eq.mp (collapse x)
  simpa using hx

Conclusion "单位元的左陪集就是 H 自身。如果所有陪集都与它相同，H 就已经包含全部群元素，因此等于顶子群。"

/-- 若顶元素也小于等于给定元素，则后者等于顶元素。 -/
TheoremDoc top_unique as "top_unique" in "群作用与指数"
NewTheorem top_unique
