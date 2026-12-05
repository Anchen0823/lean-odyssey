import Game.Metadata
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

open Polynomial Lagrange

World "Interpolation"
Level 7
Title "未采样位置的扰动"
Introduction "档案员收到两份数据表，已核验它们在参与采样的所有编号上相同，但其他编号的记录可能不同。\n\n插值只读取 s 指定的数据项。因此题面的 same 已经包含构造过程需要的全部相等信息，不必证明两个数据函数整体相等。"

Statement {F ι : Type*} [Field F] [DecidableEq ι] (s : Finset ι) (v : ι → F) (r t : ι → F) (same : ∀ i ∈ s, r i=t i) : interpolate s v r=interpolate s v t := by
  Hint "查看 `interpolate_eq_of_values_eq_on`，它要求两个数据表在哪些编号上一致？"
  Hint (hidden := true) "`exact interpolate_eq_of_values_eq_on r t same`。"
  exact interpolate_eq_of_values_eq_on r t same

Conclusion "重建结果只依赖实际参与采样的条目。未被读取的信息即使发生变化，也不会改变插值多项式。"

/-- 采样行一致的数据表有相等的重建。 -/
TheoremDoc Lagrange.interpolate_eq_of_values_eq_on as "Lagrange.interpolate_eq_of_values_eq_on" in "插值"
NewTheorem Lagrange.interpolate_eq_of_values_eq_on
