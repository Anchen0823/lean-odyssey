import Game.Metadata
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

open scoped Topology

World "Derivatives"
Level 7
Title "可导性传递数列极限"
Introduction "一座灯塔的位置记录 u n 趋于 a，而新安装的仪器 f 在 a 处有导数。绘图师想证明转换后的记录趋于 f a。\n\n可导性蕴含该点的连续性。先由导数证书取得连续性，再将其视为邻域滤子之间的收敛关系，与原数列的收敛证明复合。"

Statement (f : ℝ → ℝ) (u : ℕ → ℝ) (a m : ℝ) (hf : HasDerivAt f m a) (hu : Filter.Tendsto u Filter.atTop (𝓝 a)) : Filter.Tendsto (fun n => f (u n)) Filter.atTop (𝓝 (f a)) := by
  Hint "`hf.continuousAt` 给出 a 处的连续性，`.tendsto` 将它写成可以复合的收敛关系。"
  Hint (hidden := true) "`exact hf.continuousAt.tendsto.comp hu`。"
  exact hf.continuousAt.tendsto.comp hu

Conclusion "不必知道导数值 m 的具体大小，就能由可导性传递这个数列极限。连续性是连接导数与极限的中间性质。"

/-- 点可导蕴含在该点连续。 -/
TheoremDoc HasDerivAt.continuousAt as "HasDerivAt.continuousAt" in "微分与积分"
NewTheorem HasDerivAt.continuousAt
