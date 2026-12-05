import Game.Metadata
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

open scoped Topology

World "Derivatives"
Level 5
Title "从乘积法则得到平方求导"
Introduction "工程师将同一份读数与自身相乘，用平方记录误差大小。他想从 f 的导数证书推导平方函数的导数，而不是再做一次极限计算。\n\n可以把平方看成 f 与 f 的乘积。利用乘积法则后，两项贡献相同，将它们合并即可。"

Statement (f : ℝ → ℝ) (a p : ℝ) (hf : HasDerivAt f p a) : HasDerivAt (fun x => f x ^ 2) (2*f a*p) a := by
  Hint "先用 `have twice := hf.fun_mul hf` 构造乘积函数的导数证书，观察其导数值。"
  Hint (hidden := true) "试用 `simpa only [pow_two, two_mul, add_mul, mul_comm p (f a)] using twice`，将两个贡献整理成目标形式。"
  have twice := hf.fun_mul hf
  simpa only [pow_two, two_mul, add_mul, mul_comm p (f a)] using twice

Conclusion "平方求导的系数 2 来自乘积法则的两份相同贡献。利用已有导数证书，比直接展开差商更容易组合复杂函数。"

/-- 对一个可导函数的自然数幂应用求导规则。 -/
TheoremDoc HasDerivAt.pow as "HasDerivAt.pow" in "微分与积分"

/-- 把两倍写成同一项的和。 -/
TheoremDoc two_mul as "two_mul" in "微分与积分"

/-- 将平方写成自身与自身的乘积。 -/
TheoremDoc pow_two as "pow_two" in "微分与积分"

/-- 把两个数之和乘以第三个数展开。 -/
TheoremDoc add_mul as "add_mul" in "微分与积分"
NewTheorem HasDerivAt.pow two_mul pow_two add_mul
