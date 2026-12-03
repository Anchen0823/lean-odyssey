import Game.Metadata
import Mathlib.Data.Finset.Basic

World "Finset"
Level 3
Title "拆开删除后的成员条件"
Introduction "把删除后的成员假设还原为排除条件与原集合中的成员条件。\n\n现在从等价式左边出发。若 `rule : A ↔ B`，`rule.mp hA` 把 A 的证明变成 B 的证明。本关 B 是两个条件的合取，一次使用规则就能得到整对条件。\n\n相关练习：[插入后怎样成为成员](../finset/2)。"

Statement (s : Finset ℕ) (a b : ℕ) (h : b ∈ s.erase a) : b ≠ a ∧ b ∈ s := by
  Hint "这次从成员关系出发，选择 mem_erase 的 .mp 方向。输入 `exact Finset.mem_erase.mp h`。"
  Hint (hidden := true) "试着把 h 交给 Finset.mem_erase.mp。"
  exact Finset.mem_erase.mp h

Conclusion "合取的第一项说明 b 存活的原因，第二项说明它原来在哪里。"

NewTheorem Finset.mem_erase
