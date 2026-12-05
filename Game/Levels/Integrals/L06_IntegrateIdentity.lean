import Game.Metadata
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

open MeasureTheory

World "Integrals"
Level 6
Title "幂函数积分与一次函数"
Introduction "测量站的读数随位置 x 线性变化。工程师需要核验从 a 到 b 的总累积量。\n\n题面是恒等函数的积分公式：二次幂的端点差除以 2。它是幂函数积分公式取指数 1 的特例。"

Statement (a b : ℝ) : (∫ x in a..b, x) = (b^2-a^2)/2 := by
  Hint "在幂函数积分公式中取指数 1，就得到当前结论；Mathlib 也提供了专门的恒等函数积分定理。"
  Hint (hidden := true) "使用 `exact integral_id`。"
  exact integral_id

Conclusion "一次幂的原函数是 x²/2，积分值由原函数在两个端点的差给出。下一关将研究这个规律在一般函数上的形式。"

/-- 积分一次函数得到平方端点差的一半。 -/
TheoremDoc integral_id as "integral_id" in "微分与积分"
NewTheorem integral_id
