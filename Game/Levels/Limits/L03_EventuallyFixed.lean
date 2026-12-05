import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Topology

World "Limits"
Level 3
Title "有限个例外不影响极限"
Introduction "只有从 K 起的项已知相等。选出适用的阈值并处理未知的前缀。\n\n若想先选定见证再单独证明性质，写 `refine ⟨K, ?_⟩`。第一项填入候选的 K，问号下划线会留下一个新目标，让你接着证明。\n\n相关练习：[常数列从第零项起收敛](../limits/2)。"

Statement (u : ℕ → ℝ) (a : ℝ) (K : ℕ) (fixed : ∀ n ≥ K, u n = a) : Filter.Tendsto u Filter.atTop (𝓝 a) := by
  Hint "使用 K 作见证，再把 u n 改写成 a。输入 `apply Metric.tendsto_atTop.mpr`。"
  Hint (hidden := true) "用 fixed n hn 替换第 n 项后，simp 可以算出相等两点的距离。"
  apply Metric.tendsto_atTop.mpr
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro ε he`。"
  intro ε he
  Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。"
  Hint (strict := true) (hidden := true) "输入 `exact ⟨K, fun n hn => by simpa [fixed n hn] using {he}⟩`。"
  exact ⟨K, fun n hn => by simpa [fixed n hn] using he⟩

Conclusion "有限前缀不出现在最后的误差估计中。"

/-- 给出带占位符的证明项，把尚缺的部分变成新目标。 -/
TacticDoc refine
NewTactic refine
