import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Functions"
Level 6
Title "左逆推出单射"
Introduction "转运站新增一台恢复装置 g。工程师保证，货物先经过 f，再经过 g，会恢复原编号。\n\n这叫左逆关系：`g (f x) = x`。要证明 f 单射，可以从两个相等的输出出发，对它们应用同一个恢复函数 g。"

Statement (f g : Nat → Nat) (h : ∀ x, g (f x) = x) : Function.Injective f := by
  Hint "展开单射目标，得到输出等式 he。用 `congrArg g he` 让两边都经过恢复装置。"
  Hint (hidden := true) "按 x = g (f x) = g (f y) = y 串联三条等式。第一条需要将 `h x` 的方向翻转。"
  intro x y he
  exact Eq.trans (Eq.symm (h x)) (Eq.trans (congrArg g he) (h y))

Conclusion "左逆保证每个输入都能从自己的输出恢复，因此 f 不可能将两个不同输入送到同一个结果。"

/-- 将等式方向翻转。 -/
TheoremDoc Eq.symm as "Eq.symm" in "逻辑与等式"
NewTheorem Eq.symm
