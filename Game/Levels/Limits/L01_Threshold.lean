import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Topology

World "Limits"
Level 1
Title "给定误差后选择下标"
Introduction "分析之海的灯塔每隔一段时间发出一个读数 u n。绘图师认为它最终会稳定在 a 附近，但要为任何给定的精度提供保证。\n\n`Filter.Tendsto u Filter.atTop (𝓝 a)` 表示 u 在下标趋于无穷时收敛于 a。给定正误差 ε，需要找到自然数 N，使所有 n ≥ N 的读数与 a 的距离严格小于 ε。Lean 用 `dist` 表示距离，在实数上就是差的绝对值。"

Statement (u : ℕ → ℝ) (a : ℝ) (hu : Filter.Tendsto u Filter.atTop (𝓝 a)) (ε : ℝ) (he : 0 < ε) : ∃ N, ∀ n ≥ N, |u n - a| < ε := by
  Hint "先用 `Metric.tendsto_atTop.mp hu ε he` 取得一个阈值和关于所有后续下标的距离估计。"
  Hint (hidden := true) "用 `obtain ⟨N, hN⟩ := ...` 拆出见证；再用 `Real.dist_eq` 将 `hN n hn` 中的距离改写成绝对值。"
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu ε he
  exact ⟨N, fun n hn => by simpa only [Real.dist_eq] using hN n hn⟩

Conclusion "你已把抽象的收敛假设转换成可以直接使用的尾部估计。N 可以随 ε 改变，却不能再随 n 改变；这是 ε–N 定义中量词顺序的关键。"

/-- 用每个正误差对应的尾部距离界描述收敛。 -/
TheoremDoc Metric.tendsto_atTop as "Metric.tendsto_atTop" in "极限与级数"

/-- 从一个已知命题里取出存在见证及其性质。 -/
TacticDoc obtain

/-- 化简目标与给出的证明，检查二者是否一致。 -/
TacticDoc simpa
NewTactic obtain simpa

/-- dist x y 表示度量空间里两点的距离。 -/
DefinitionDoc Dist.dist as "Dist.dist" in "极限与微积分"
NewDefinition Dist.dist

/-- 两个实数的距离等于它们的差的绝对值。 -/
TheoremDoc Real.dist_eq as "Real.dist_eq" in "极限与级数"
NewTheorem Metric.tendsto_atTop Real.dist_eq
