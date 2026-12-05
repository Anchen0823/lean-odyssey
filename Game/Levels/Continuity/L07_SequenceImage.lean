import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology

World "Continuity"
Level 7
Title "把连续函数应用于收敛数列"
Introduction "灯塔的位置记录 u n 收敛于 a。导航仪会将每条记录转换成 f (u n)，绘图师想知道转换后的记录是否趋于 f a。\n\n连续性给出输入所需的半径，数列收敛性则告诉你从哪个下标起能满足该半径。将 ε–δ 和 ε–N 两份证书连接起来。"

Statement (f : ℝ → ℝ) (u : ℕ → ℝ) (a : ℝ) (hf : ContinuousAt f a) (hu : Filter.Tendsto u Filter.atTop (𝓝 a)) : Filter.Tendsto (fun n => f (u n)) Filter.atTop (𝓝 (f a)) := by
  Hint "先用 hf 对最终 ε 取得正半径 δ，再对 hu 使用 δ，取得数列尾部的阈值。"
  Hint (hidden := true) "最后对任意 n ≥ N，先用尾部估计得到输入接近 a，再用连续性规则得到输出接近 f a。"
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨δ, hd, near⟩ := Metric.continuousAt_iff.mp hf ε he
  Hint "数列项只要离 a 小于 {δ} 就够了。将这个正半径传给数列的收敛假设。"
  obtain ⟨N, tail⟩ := Metric.tendsto_atTop.mp hu δ hd
  exact ⟨N, fun n hn => near (tail n hn)⟩

Conclusion "只要 f 在极限点 a 连续，就可以将极限传到函数值上。这一证明没有要求 f 在整个实数轴都连续。"
