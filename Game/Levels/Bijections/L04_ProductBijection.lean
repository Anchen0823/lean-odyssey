import Game.Metadata
import Mathlib.Logic.Equiv.Set

World "Bijections"
Level 4
Title "独立改变两坐标"
Introduction "两种货物的编号分别由等价 e、d 转换，工程师想将它们组成一个同时处理两坐标的系统。\n\n每个坐标都可以独立恢复，因此整体也可以恢复。库中的 `Equiv.prodCongr` 将两个等价组合为乘积类型间的等价。"

Statement {α β γ δ : Type*} (e : α ≃ β) (d : γ ≃ δ) : Function.Bijective (fun p : α × γ => (e p.1,d p.2)) := by
  Hint "寻找由 α ≃ β 和 γ ≃ δ 构造 α × γ ≃ β × δ 的定理。"
  Hint (hidden := true) "`exact (e.prodCongr d).bijective`。"
  exact (e.prodCongr d).bijective

Conclusion "独立的可逆坐标变换可以组成可逆的整体变换。证明整体双射时，构造具体等价往往比重新分别证明单射、满射更直接。"

/-- 逐坐标运输两个等价，得到乘积类型之间的等价。 -/
DefinitionDoc Equiv.prodCongr as "Equiv.prodCongr" in "函数与等价"
NewDefinition Equiv.prodCongr
