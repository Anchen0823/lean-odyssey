import Game.Metadata
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory

World "Integrals"
Level 6
Title "幂函数积分与一次函数"
Introduction "从幂函数积分公式取指数 1，化简新指数和分母。\n\n相关练习：[积分对被积函数可加](../integrals/5)。"

Statement (a b : ℝ) : (∫ x in a..b, x) = (b^2-a^2)/2 := by
  Hint "在 integral_pow 中令 n = 1。输入 `exact integral_id`。"
  Hint (hidden := true) "integral_id 已把这个特例整理成公式。"
  exact integral_id

Conclusion "被积函数是一次幂，原函数出现的是二次幂与系数二分之一。"

/-- 积分一次函数得到平方端点差的一半。 -/
TheoremDoc integral_id as "integral_id" in "微分与积分"
NewTheorem integral_id
