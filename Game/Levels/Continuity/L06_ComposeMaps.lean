import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Topology

World "Continuity"
Level 6
Title "沿着复合逆向选择两个半径"
Introduction "两台导航仪串联：内层 f 先处理位置，外层 g 再处理 f 的读数。现在只给出两台设备各自的连续性证书，要求证明整个系统连续。\n\n数据依次经过 f、g，但误差要求必须反向传递。先让 g 根据最终误差 ε 给出中间容差，再让 f 根据这个中间容差选择输入半径。"

Statement (f g : ℝ → ℝ) (a : ℝ) (hf : ContinuousAt f a) (hg : ContinuousAt g (f a)) : ContinuousAt (fun x => g (f x)) a := by
  Hint "先对 hg 使用最终误差 ε，得到中间半径 r 及其正性。再把 r 传给 hf。"
  Hint (hidden := true) "得到 inner 和 outer 两份控制规则后，`outer (inner hx)` 将输入距离界转换为最终输出界。"
  apply Metric.continuousAt_iff.mpr
  intro ε he
  obtain ⟨r, hr, outer⟩ := Metric.continuousAt_iff.mp hg ε he
  Hint "现在外层要求输入距离小于 {r}。将这个半径作为内层的输出容差，而不是再次使用原来的 ε。"
  obtain ⟨δ, hd, inner⟩ := Metric.continuousAt_iff.mp hf r hr
  exact ⟨δ, hd, fun _ hx => outer (inner hx)⟩

Conclusion "复合连续性的关键是中间误差预算，而不是同时把 ε 传给两台设备。内层负责满足外层的输入要求，两份证书才能正确连接。"
