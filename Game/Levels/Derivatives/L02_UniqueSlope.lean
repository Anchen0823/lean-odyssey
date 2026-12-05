import Game.Metadata
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

open scoped Topology

World "Derivatives"
Level 2
Title "同一点的两个斜率"
Introduction "两位测量师为同一条曲线在同一点 a 分别提交了导数 m、n 的证书。仪器只能保存一个变化率，你需要核验两个候选值是否一致。\n\n两份证书都能给出关于 `deriv f a` 的等式。把它们连接起来，不必重新使用导数定义。"

Statement (f : ℝ → ℝ) (a m n : ℝ) (hm : HasDerivAt f m a) (hn : HasDerivAt f n a) : m = n := by
  Hint "由 hm、hn 分别得到 deriv f a = m 和 deriv f a = n。第一条等式需要怎样调整方向？"
  Hint (hidden := true) "`Eq.trans (Eq.symm hm.deriv) hn.deriv` 将 m、deriv f a、n 连接起来。"
  exact Eq.trans (Eq.symm hm.deriv) hn.deriv

Conclusion "导数在给定点处唯一。多个不同的证明过程可以得到同一个导数值；关键是它们证明的是同一函数在同一点的导数。"

/-- 同一点的点导数唯一。 -/
TheoremDoc HasDerivAt.unique as "HasDerivAt.unique" in "微分与积分"
NewTheorem HasDerivAt.unique
