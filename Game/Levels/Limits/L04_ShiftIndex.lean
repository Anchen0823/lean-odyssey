import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Topology

World "Limits"
Level 4
Title "删去首项"
Introduction "档案员整理灯塔日志时漏掉了第一条记录，新数列变成 `fun n => u (n + 1)`。原来的收敛结论是否还有效？\n\n给定 ε 后，先从原数列取出阈值 N，再检查新数列的第 n 项对应原数列的哪个下标。"

Statement (u : ℕ → ℝ) (a : ℝ) (hu : Filter.Tendsto u Filter.atTop (𝓝 a)) : Filter.Tendsto (fun n => u (n + 1)) Filter.atTop (𝓝 a) := by
  Hint "先展开目标并从 hu 取得同一个 ε 对应的阈值和尾部估计。"
  Hint (hidden := true) "选择原来的 N。任取 n ≥ N 后，使用 `hN (n + 1) (by omega)`（hN 为尾部估计）。"
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu ε he
  exact ⟨N, fun n hn => hN (n + 1) (by omega)⟩

Conclusion "删去第一项不改变极限。复用原阈值即可，因为 n ≥ N 意味着 n + 1 ≥ N。这种下标变换不需要重新估计误差。"
