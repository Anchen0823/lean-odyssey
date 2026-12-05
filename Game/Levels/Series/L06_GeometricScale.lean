import Game.Metadata
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Filter
open scoped Topology BigOperators

World "Series"
Level 6
Title "缩放几何级数"
Introduction "船舱的一项误差每轮缩小为上一轮的 r 倍，最初为 a。工程师希望计算全部轮次的误差总和。\n\n题面要求 0≤r<1，这是非负公比的几何级数收敛条件。先获取首项为 1 的求和证书，再将每项乘以 a，最后从证书读取 `tsum` 的值。"

Statement (a r : ℝ) (hr : 0 ≤ r) (h1 : r < 1) : (∑' n : ℕ, a*r^n) = a*(1-r)⁻¹ := by
  Hint "`hasSum_geometric_of_lt_one hr h1` 提供首项为一的求和证书，使用 `.mul_left a` 缩放。"
  Hint (hidden := true) "`exact ((hasSum_geometric_of_lt_one hr h1).mul_left a).tsum_eq`。"
  exact ((hasSum_geometric_of_lt_one hr h1).mul_left a).tsum_eq

Conclusion "几何级数的和为 a/(1−r)。首项 a 可以是任意实数；限制公比是为了保证收敛，而不是限制首项的符号。"

/-- 给公比非负且严格小于一的几何级数求和。 -/
TheoremDoc hasSum_geometric_of_lt_one as "hasSum_geometric_of_lt_one" in "极限与级数"

/-- 计算公比非负且严格小于一的几何总和。 -/
TheoremDoc tsum_geometric_of_lt_one as "tsum_geometric_of_lt_one" in "极限与级数"
NewTheorem hasSum_geometric_of_lt_one tsum_geometric_of_lt_one
