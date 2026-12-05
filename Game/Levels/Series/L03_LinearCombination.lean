import Game.Metadata
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Filter
open scoped Topology BigOperators

World "Series"
Level 3
Title "两条误差序列的线性组合"
Introduction "绘图师有两条已经求和的误差流 f、g，希望将它们分别按固定实数 a、b 缩放后叠加。\n\n题面已给出两份 `HasSum` 证书。先使用数乘规则分别转换证书，再用加法规则组合，便能得到新级数的完整收敛证据。"

Statement (f g : ℕ → ℝ) (a b u v : ℝ) (hf : HasSum f u) (hg : HasSum g v) : HasSum (fun n => a*f n+b*g n) (a*u+b*v) := by
  Hint "从 `hf.mul_left a` 和 `hg.mul_left b` 取得缩放后的求和证书。"
  Hint (hidden := true) "`exact (hf.mul_left a).add (hg.mul_left b)`。"
  exact (hf.mul_left a).add (hg.mul_left b)

Conclusion "有限个已收敛级数可以作固定系数的线性组合。这里不只是计算两个数的和，而是构造新序列确实具有相应和值的证明。"

/-- 用固定系数缩放无穷和证书。 -/
TheoremDoc HasSum.mul_left as "HasSum.mul_left" in "极限与级数"

/-- 把两个级数逐项相加。 -/
TheoremDoc HasSum.add as "HasSum.add" in "极限与级数"
NewTheorem HasSum.mul_left HasSum.add
