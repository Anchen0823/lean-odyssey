import Game.Metadata
import Lean

World "Quantifiers"
Level 7
Title "交换量词会怎样"
Introduction "证明逐点选择后继是可行的，但找不到适用于所有输入的同一个输出。"

Statement : (∀ x : Nat, ∃ y : Nat, y = x + 1) ∧ ¬ (∃ y : Nat, ∀ x : Nat, y = x + 1) := by
  Hint "第一项允许见证依赖 x。第二项的见证要同时满足在 0 和 1 处的要求。"
  Hint (hidden := true) "假设统一的见证为 y。除了比较两个固定输入，也可以令输入正好是 y。"
  constructor
  · intro x
    exact ⟨x + 1, Eq.refl _⟩
  · intro he
    rcases he with ⟨y, hy⟩
    specialize hy y
    omega

Conclusion "全称在前时见证可随输入变化；存在在前时只能预先选一个见证。"

/-- 每个对象等于其自身。Eq.refl x 的类型是 x = x。 -/
DefinitionDoc Eq.refl as "Eq.refl" in "逻辑与等式"
NewDefinition Eq.refl
