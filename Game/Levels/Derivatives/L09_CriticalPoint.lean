import Game.Metadata
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

open scoped Topology

World "Derivatives"
Level 9
Title "挑战：确定二次函数的临界点"
Introduction "工程师正在分析二次误差函数 x²-4x+5，希望找到瞬时变化率为零的位置。\n\n这是独立综合挑战。题目要求双向刻画：导数为零当且仅当参考点 a 等于 2。注意本关只要求确定临界点，并不要求证明它一定是最小值。"

Statement (a : ℝ) : deriv (fun x : ℝ => x^2-4*x+5) a = 0 ↔ a=2 := by
  have cert := ((hasDerivAt_pow 2 a).fun_sub (hasDerivAt_const_mul (x := a) (4:ℝ))).add_const 5
  have slope : deriv (fun x : ℝ => x^2-4*x+5) a = 2*a-4 := by simpa using cert.deriv
  rw [slope]
  constructor <;> intro h <;> linarith

Conclusion "将导数化为 2a-4，再解线性方程，就能唯一确定临界点。导数为零本身不保证极值；判断极值还需要额外的数学依据。"

/-- 逐点相减的两个函数可以逐项求导。 -/
TheoremDoc HasDerivAt.fun_sub as "HasDerivAt.fun_sub" in "微分与积分"
NewTheorem HasDerivAt.fun_sub
