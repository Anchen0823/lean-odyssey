import Game.Metadata
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

open Polynomial Lagrange

World "Interpolation"
Level 7
Title "未采样位置的扰动"
Introduction "两份数据表在所采样的行上相同，证明即使别的行不同也会生成同一多项式。\n\n相关练习：[预算与模型复杂度](../interpolation/6)。"

Statement {F ι : Type*} [Field F] [DecidableEq ι] (s : Finset ι) (v : ι → F) (r t : ι → F) (same : ∀ i ∈ s, r i=t i) : interpolate s v r=interpolate s v t := by
  Hint "构造插值时仅在 s 指定的行上求和。"
  Hint (hidden := true) "逐个采样点交换两份表的值。 输入 `exact interpolate_eq_of_values_eq_on r t same`。"
  exact interpolate_eq_of_values_eq_on r t same

Conclusion "未参与采样的条目不影响结果。"

/-- 采样行一致的数据表有相等的重建。 -/
TheoremDoc Lagrange.interpolate_eq_of_values_eq_on as "Lagrange.interpolate_eq_of_values_eq_on" in "插值"
NewTheorem Lagrange.interpolate_eq_of_values_eq_on
