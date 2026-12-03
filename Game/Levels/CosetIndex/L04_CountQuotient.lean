import Game.Metadata
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Basic

World "CosetIndex"
Level 4
Title "用陪集数读指数"
Introduction "已知三十六阶群有一个九阶子群，求它的左陪集数。\n\n相关练习：[同时平移两个代表元](../cosetindex/3)。"

Statement {G : Type*} [Group G] (H : Subgroup G) (order : Nat.card G=36) (suborder : Nat.card H=9) : Nat.card (G ⧸ H)=4 := by
  Hint "每个陪集包含相同数量的元素。输入 `have count := H.card_mul_index`。"
  Hint (hidden := true) "用指数乘子群阶等于群阶，并将指数读作陪集数。"
  have count := H.card_mul_index
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [order,suborder] at {count}`。"
  rw [order,suborder] at count
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [← H.index_eq_card]`。"
  rw [← H.index_eq_card]
  Hint (strict := true) "把当前自然数或整数目标和左栏条件交给整数线性算术检查。输入 `omega`。"
  omega

Conclusion "在有限群里，陪集计数将元素总数分成等大的块。"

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
