import Game.Metadata
import Mathlib.Data.Finset.Card

World "Counting"
Level 7
Title "映射什么时候保留个数"
Introduction "仓库改用函数 f 将旧编号转换成新编号。有些旧编号可能被转换成相同的新编号，管理员想知道转换后的种类数会怎样变化。\n\n`s.image f` 表示所有旧编号在 f 下的像。目标有两项：任意 f 都不会增加像的基数；如果 f 是单射，像的基数恰好不变。"

Statement (s : Finset Nat) (f : Nat → Nat) : (s.image f).card ≤ s.card ∧ (Function.Injective f → (s.image f).card = s.card) := by
  Hint "先用 `constructor` 拆开两个结论。第二项是蕴含，需要先引入单射假设。"
  Hint (hidden := true) "第一项用 `Finset.card_image_le`；第二项在引入 hf 后用 `Finset.card_image_of_injective s hf`。"
  constructor
  · exact Finset.card_image_le
  · intro hf
    exact Finset.card_image_of_injective s hf

Conclusion "像的大小由是否发生碰撞决定。全局单射是这里使用的充分条件，更一般地，只要 f 在集合 s 的元素之间没有碰撞，就能保留基数。"

/-- 像集合的基数不超过输入集合的基数。 -/
TheoremDoc Finset.card_image_le as "Finset.card_image_le" in "组合计数"
/-- 若 f 单射，像集合与原集合基数相同。 -/
TheoremDoc Finset.card_image_of_injective as "Finset.card_image_of_injective" in "组合计数"
NewTheorem Finset.card_image_le Finset.card_image_of_injective
