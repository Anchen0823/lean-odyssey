import Game.Metadata
import Mathlib.Data.Set.Basic

World "Sets"
Level 1
Title "集合由条件定义"
Introduction "把条件写成集合，再用已知的不等式证明成员关系。\n\n花括号里的竖线读成“满足”。例如 `x ∈ {n : ℕ | n < 4}` 按定义就是 `x < 4`，对应的证明可以直接交给 `exact`。\n\n相关练习：[删除之后再放回](../finset/6)。"

Statement (x : ℕ) (h : x < 4) : x ∈ ({n : ℕ | n < 4} : Set ℕ) := by
  Hint "展开花括号的含义，得到哪条已知不等式？输入 `exact h`。"
  Hint (hidden := true) "在这里 x 属于集合的目标，按定义就是 x < 4。"
  exact h

Conclusion "按谓词定义的集合允许直接使用该谓词的证明。"

/-- Set α 是由成员谓词描述的集合。 -/
DefinitionDoc Set as "Set" in "集合与划分"
NewDefinition Set
