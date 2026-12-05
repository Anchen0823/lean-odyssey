import Game.Metadata
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Basic

World "CosetIndex"
Level 4
Title "用陪集数读指数"
Introduction "神殿有 36 种操作，其中 H 包含 9 种。档案员按照左陪集整理这些操作，想知道最终需要多少个分类标签。\n\n`H.index` 表示 H 在 G 中的指数，也就是左陪集的数量。有限群中，子群阶乘指数等于整个群的阶。先取得该乘法等式，再代入已知数据。"

Statement {G : Type*} [Group G] (H : Subgroup G) (order : Nat.card G=36) (suborder : Nat.card H=9) : Nat.card (G ⧸ H)=4 := by
  Hint "用 `have count := H.card_mul_index` 取得子群阶与指数的乘法等式。"
  Hint (hidden := true) "用 `rw [order,suborder] at count`，再利用 `rw [← H.index_eq_card]` 将目标换成指数等式，交给 `omega`。"
  have count := H.card_mul_index
  rw [order,suborder] at count
  rw [← H.index_eq_card]
  omega

Conclusion "36 个群元素被划分成大小为 9 的等大块，所以共有 4 个陪集。这是拉格朗日定理在陪集计数中的直接应用。"

/-- 左陪集的个数。 -/
DefinitionDoc Subgroup.index as "Subgroup.index" in "群与环"

/-- 子群阶乘以指数得到环境群的阶。 -/
TheoremDoc Subgroup.card_mul_index as "Subgroup.card_mul_index" in "群作用与指数"

/-- 将指数解释为陪集类型的基数。 -/
TheoremDoc Subgroup.index_eq_card as "Subgroup.index_eq_card" in "群作用与指数"

/-- 交换两个因子的子群阶公式。 -/
TheoremDoc Subgroup.index_mul_card as "Subgroup.index_mul_card" in "群作用与指数"
NewDefinition Subgroup.index
NewTheorem Subgroup.card_mul_index Subgroup.index_eq_card Subgroup.index_mul_card
