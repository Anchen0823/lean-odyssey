import Game.Metadata
import Mathlib.Data.Set.Basic

World "Sets"
Level 1
Title "集合由条件定义"
Introduction "绘图师不再逐个列出海域内的位置，而是给出一条划定海域的规则：编号小于 4 的地方都在图上。\n\n`{n : ℕ | n < 4}` 表示满足 `n < 4` 的所有自然数构成的集合。在 Lean 中，证明 x 属于这个集合，就是证明 x 满足定义中的条件。"

Statement (x : ℕ) (h : x < 4) : x ∈ ({n : ℕ | n < 4} : Set ℕ) := by
  Hint "把目标中的集合定义代入 x。得到的命题在假设区里出现过吗？"
  Hint (hidden := true) "`h : x < 4` 与目标按定义相同，试试 `exact h`。"
  exact h

Conclusion "集合并不一定要由一张有限清单表示。`Set ℕ` 可以直接用关于自然数的谓词来描述；成员资格就是该谓词在具体元素处成立的证明。"

/-- Set α 是由成员谓词描述的集合。 -/
DefinitionDoc Set as "Set" in "集合与划分"
NewDefinition Set
