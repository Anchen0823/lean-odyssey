import Game.Metadata
import Mathlib.Data.Finset.Basic

World "Finset"
Level 2
Title "插入后怎样成为成员"
Introduction "把 a 放进集合 s，原来就在 s 里的 b 会留下来。看右侧的 Finset.mem_insert 定理卡，它给了两个入选条件：等于新元素，或原来就在集合里。\n\n`apply Finset.mem_insert.mpr` 会把成员目标换成这两个条件的“或”。这里 .mpr 表示用等价式右边的证据证明左边。每次执行一行，就能看到下一步需要什么。 [写法速查](/odyssey-review/syntax.html#iff)\n\n相关练习：[集合里的一个数](../finset/1)。"

Statement (s : Finset ℕ) (a b : ℕ) (hb : b ∈ s) : b ∈ insert a s := by
  Hint "先输入 `apply Finset.mem_insert.mpr`。此时 Lean 会把“怎样成为成员”显示成两个备选条件。"
  apply Finset.mem_insert.mpr
  Hint "目标现在是 b = a ∨ b ∈ s。假设 {hb} 证明的是右边那项。输入 `right` 选择它。"
  right
  Hint "目标只剩 b ∈ s，和 {hb} 的类型相同。输入 `exact {hb}`。"
  exact hb

Conclusion "构造成员关系时使用等价式的 .mpr 方向。"

NewTheorem Finset.mem_insert
NewTactic apply
