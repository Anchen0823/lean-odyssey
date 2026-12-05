import Game.Metadata
import Mathlib.Logic.Equiv.Set

World "Bijections"
Level 1
Title "用逆映射识别输入"
Introduction "函数之城安装了能够来回转运的通道。`e : α ≃ β` 不仅说明两个类型之间存在双射，还保存了正向函数、逆函数及往返恒等的证明。\n\n这关比较同一个转运事实的两种说法：从 x 正向到达 y，或者从 y 逆向恢复 x。"

Statement {α β : Type*} (e : α ≃ β) (x : α) (y : β) : e x = y ↔ x=e.symm y := by
  Hint "两个方向各引入一个等式，将未知的输出或输入替换为已知函数值。"
  Hint (hidden := true) "每个方向都可先用 `rintro rfl` 进行替换，再用 `simp` 化简往返。"
  constructor
  · rintro rfl
    simp
  · rintro rfl
    simp

Conclusion "`e.symm` 是可直接调用的逆映射。一个 `Equiv` 对象不仅表达集合等势，还包含具体的转换方法。"

/-- 保存正向、逆向函数及两个复合恒等式。 -/
DefinitionDoc Equiv as "Equiv" in "函数与等价"

/-- 将输入等于逆像与其正向输出等式联系起来。 -/
TheoremDoc Equiv.eq_symm_apply as "Equiv.eq_symm_apply" in "函数与等价"

NewTheorem Equiv.eq_symm_apply

/-- 把一个等价的正向与逆向交换，得到反方向的等价。 -/
DefinitionDoc Equiv.symm as "Equiv.symm" in "函数与等价"
NewDefinition Equiv Equiv.symm
