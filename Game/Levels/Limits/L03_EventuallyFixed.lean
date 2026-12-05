import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Topology

World "Limits"
Level 3
Title "有限个例外不影响极限"
Introduction "另一座灯塔前 K 次的记录已经损坏，但从编号 K 开始，每次读数都恰好等于 a。\n\n要证明数列收敛，不需要修复前面的记录。只要给出一个阈值，使其后每项满足误差要求，就足够了。"

Statement (u : ℕ → ℝ) (a : ℝ) (K : ℕ) (fixed : ∀ n ≥ K, u n = a) : Filter.Tendsto u Filter.atTop (𝓝 a) := by
  Hint "展开收敛目标，引入正误差。题面给出的 fixed 从哪个下标开始适用？"
  Hint (hidden := true) "取 N = K，随后引入 n、hn。`fixed n hn` 给出 u n = a，用 `simpa [fixed n hn] using he` 化简距离。"
  apply Metric.tendsto_atTop.mpr
  intro ε he
  exact ⟨K, fun n hn => by simpa [fixed n hn] using he⟩

Conclusion "有限个例外不会影响数列的极限。`refine ⟨K, ?_⟩` 可以先确定存在见证，再专门证明剩余的尾部性质。"

/-- 给出带占位符的证明项，把尚缺的部分变成新目标。 -/
TacticDoc refine
NewTactic refine
