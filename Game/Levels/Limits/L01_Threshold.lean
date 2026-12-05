import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Topology

World "Limits"
Level 1
Title "给定误差后选择下标"
Introduction "把实数列收敛的滤子记号翻译成一个可以使用的误差界。\n\n若 h 证明“存在一个合适的数”，写 `obtain ⟨n, hn⟩ := h`，会同时得到这个数 n 和它的性质 hn。`simpa only [规则] using hn` 会用指定规则化简目标和 hn，再检查它们是否相同。\n\n相关练习：[经过中间点](../distance/7)。"

Statement (u : ℕ → ℝ) (a : ℝ) (hu : Filter.Tendsto u Filter.atTop (𝓝 a)) (ε : ℝ) (he : 0 < ε) : ∃ N, ∀ n ≥ N, |u n - a| < ε := by
  Hint "Metric.tendsto_atTop 中的 N 可以依赖 ε。输入 `obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu ε he`。"
  Hint (hidden := true) "对 hu 使用 Metric.tendsto_atTop.mp，再用 Real.dist_eq 改写距离。"
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu ε he
  Hint (strict := true) "这一步可用 `Real.dist_eq`。两个实数的距离等于它们的差的绝对值。"
  Hint (strict := true) (hidden := true) "输入 `exact ⟨{N}, fun n hn => by simpa only [Real.dist_eq] using {hN} n hn⟩`。"
  exact ⟨N, fun n hn => by simpa only [Real.dist_eq] using hN n hn⟩

Conclusion "一个 N 同时控制它之后的每一项。"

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
