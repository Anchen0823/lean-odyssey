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
Introduction "让乘积法则的两个因子相同，化简斜率中的两个重复贡献。\n\n相关练习：[两个随点变化的因子](../derivatives/4)。"

Statement (f : ℝ → ℝ) (a p : ℝ) (hf : HasDerivAt f p a) : HasDerivAt (fun x => f x ^ 2) (2*f a*p) a := by
  Hint "先写成 f x * f x，两个交叉项可用环等式合并。输入 `have twice := hf.fun_mul hf`。"
  Hint (hidden := true) "也可以使用 hf.pow 2，再化简指数和系数。"
  have twice := hf.fun_mul hf
  Hint (strict := true) "这一步可用 `pow_two`。将平方写成自身与自身的乘积。输入 `simpa only [pow_two, two_mul, add_mul, mul_comm p (f a)] using {twice}`。"
  simpa only [pow_two, two_mul, add_mul, mul_comm p (f a)] using twice

Conclusion "平方规则的系数 2 有两个来自乘积法则的来源。"

/-- 对一个可导函数的自然数幂应用求导规则。 -/
TheoremDoc HasDerivAt.pow as "HasDerivAt.pow" in "微分与积分"

/-- 把两倍写成同一项的和。 -/
TheoremDoc two_mul as "two_mul" in "微分与积分"

/-- 将平方写成自身与自身的乘积。 -/
TheoremDoc pow_two as "pow_two" in "微分与积分"

/-- 把两个数之和乘以第三个数展开。 -/
TheoremDoc add_mul as "add_mul" in "微分与积分"
NewTheorem HasDerivAt.pow two_mul pow_two add_mul
