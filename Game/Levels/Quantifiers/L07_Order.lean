import Game.Metadata
import Lean

World "Quantifiers"
Level 7
Title "交换量词会怎样"
Introduction "证明逐点选择后继是可行的，但找不到适用于所有输入的同一个输出。\n\n相关练习：[与所有自然数相等的数](../quantifiers/6)。"

Statement : (∀ x : Nat, ∃ y : Nat, y = x + 1) ∧ ¬ (∃ y : Nat, ∀ x : Nat, y = x + 1) := by
  Hint "第一项允许见证依赖 x。第二项的见证要同时满足在 0 和 1 处的要求。输入 `constructor`。"
  Hint (hidden := true) "假设统一的见证为 y。除了比较两个固定输入，也可以令输入正好是 y。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro x`。"
    intro x
    Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。"
    Hint (strict := true) (hidden := true) "输入 `exact ⟨{x} + 1, Eq.refl _⟩`。"
    exact ⟨x + 1, Eq.refl _⟩
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro he`。"
    intro he
    Hint (strict := true) "把假设拆成可以单独引用的证据。尖括号取出同一份证据的几个部分，竖线分出不同情况。输入 `rcases {he} with ⟨y, hy⟩`。"
    rcases he with ⟨y, hy⟩
    Hint (strict := true) "把给定参数代入假设，得到适用于当前对象的结论。"
    Hint (strict := true) (hidden := true) "输入 `specialize {hy} {y}`。"
    specialize hy y
    Hint (strict := true) "把当前自然数或整数目标和左栏条件交给整数线性算术检查。输入 `omega`。"
    omega

Conclusion "全称在前时见证可随输入变化；存在在前时只能预先选一个见证。"

/-- 每个对象等于其自身。Eq.refl x 的类型是 x = x。 -/
DefinitionDoc Eq.refl as "Eq.refl" in "逻辑与等式"
NewDefinition Eq.refl
