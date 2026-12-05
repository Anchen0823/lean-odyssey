import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Functions"
Level 8
Title "把两种性质配对"
Introduction "组合上一组关卡中独立的两个性质。\n\n相关练习：[右逆推出满射](../functions/7)。"

Statement (f : Nat → Nat) (hinj : Function.Injective f) (hsurj : Function.Surjective f) : Function.Bijective f := by
  Hint "按定义，双射同时要求单射和满射。输入 `exact ⟨hinj, hsurj⟩`。"
  Hint (hidden := true) "用一对 ⟨_, _⟩ 依次放入单射与满射证明。"
  exact ⟨hinj, hsurj⟩

Conclusion "证明某函数是双射时，可以分别寻找左逆和右逆。"

/-- 双射同时具有单射性与满射性。 -/
DefinitionDoc Function.Bijective as "Bijective" in "函数与等价"
NewDefinition Function.Bijective
