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
Introduction "解释两个正确的一阶近似为何在同一点给出相同斜率。\n\n相关练习：[把导数证书读成数值等式](../derivatives/1)。"

Statement (f : ℝ → ℝ) (a m n : ℝ) (hm : HasDerivAt f m a) (hn : HasDerivAt f n a) : m = n := by
  Hint "把两个候选值都和 deriv f a 比较。"
  Hint (hidden := true) "用 Eq.trans 将第一个证书的等式反向连接到第二个。 输入 `exact Eq.trans (Eq.symm hm.deriv) hn.deriv`。"
  exact Eq.trans (Eq.symm hm.deriv) hn.deriv

Conclusion "后续可以自由选择方便的求导证书，斜率相同。"

/-- 同一点的点导数唯一。 -/
TheoremDoc HasDerivAt.unique as "HasDerivAt.unique" in "微分与积分"
NewTheorem HasDerivAt.unique
