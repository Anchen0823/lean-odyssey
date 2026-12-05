import Game.Metadata
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

open scoped Topology

World "Derivatives"
Level 6
Title "按取值点组合导数证书"
Introduction "导航系统先把位置 x 转为中间信号 f x，再用 g 处理该信号。工程师希望知道整体系统在 a 处的瞬时变化率。\n\n链式法则要求外层函数在中间点 f a 处可导，而非在原来的 a 处可导。给定内层导数 p 与外层导数 q，组合两份证书。"

Statement (f g : ℝ → ℝ) (a p q : ℝ) (hf : HasDerivAt f p a) (hg : HasDerivAt g q (f a)) : HasDerivAt (fun x => g (f x)) (q*p) a := by
  Hint "检查 hf 与 hg 的最后一个参数：一个是 a，一个是 f a。它们正好形成可复合的证书。"
  Hint (hidden := true) "`hg.comp a hf` 构造复合的导数证书；使用 `simpa only [Function.comp_def]` 与题面的函数写法匹配。"
  simpa only [Function.comp_def] using hg.comp a hf

Conclusion "复合函数的导数由外层变化率 q 与内层变化率 p 相乘得到。外层取导点必须与内层在原参考点的输出相符。"

/-- 沿正确的内外函数和取值点应用链式法则。 -/
TheoremDoc HasDerivAt.comp as "HasDerivAt.comp" in "微分与积分"

/-- 把函数复合展开为逐点应用的表达式。 -/
TheoremDoc Function.comp_def as "Function.comp_def" in "微分与积分"
NewTheorem HasDerivAt.comp Function.comp_def
