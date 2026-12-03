import Game.Metadata
import Mathlib.Logic.Equiv.Set

World "Bijections"
Level 4
Title "独立改变两坐标"
Introduction "将两个等价逐坐标作用到有序对，证明整个变换仍然双射。\n\n相关练习：[从双射恢复唯一输入](../bijections/3)。"

Statement {α β γ δ : Type*} (e : α ≃ β) (d : γ ≃ δ) : Function.Bijective (fun p : α × γ => (e p.1,d p.2)) := by
  Hint "两个坐标可分别逆转。输入 `exact (e.prodCongr d).bijective`。"
  Hint (hidden := true) "Equiv.prodCongr 形成乘积等价。"
  exact (e.prodCongr d).bijective

Conclusion "可逆的坐标变换能够逐项组合。"

/-- 逐坐标运输两个等价，得到乘积类型之间的等价。 -/
DefinitionDoc Equiv.prodCongr as "Equiv.prodCongr" in "函数与等价"
NewDefinition Equiv.prodCongr
