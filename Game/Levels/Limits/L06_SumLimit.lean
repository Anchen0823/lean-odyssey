import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Topology

World "Limits"
Level 6
Title "把误差预算分给两个数列"
Introduction "分别选择两个阈值，证明从较大的阈值起和数列满足要求。\n\n相关练习：[极限为正时尾部为正](../limits/5)。"

Statement (u v : ℕ → ℝ) (a b : ℝ) (hu : Filter.Tendsto u Filter.atTop (𝓝 a)) (hv : Filter.Tendsto v Filter.atTop (𝓝 b)) : Filter.Tendsto (fun n => u n + v n) Filter.atTop (𝓝 (a + b)) := by
  Hint "对两个数列各使用 ε / 2。绝对值三角不等式合并误差。输入 `apply Metric.tendsto_atTop.mpr`。"
  Hint (hidden := true) "le_max_left 和 le_max_right 分别保证两个阈值都已达到。"
  apply Metric.tendsto_atTop.mpr
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro ε he`。"
  intro ε he
  Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have half : 0 < {ε} / 2 := by linarith`。"
  have half : 0 < ε / 2 := by linarith
  Hint (strict := true) "从已有证明中取出见证和它满足的条件，下一步可以分别引用它们。输入 `obtain ⟨A, hA⟩ := Metric.tendsto_atTop.mp hu ({ε} / 2) {half}`。"
  obtain ⟨A, hA⟩ := Metric.tendsto_atTop.mp hu (ε / 2) half
  Hint (strict := true) "从已有证明中取出见证和它满足的条件，下一步可以分别引用它们。输入 `obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp hv ({ε} / 2) {half}`。"
  obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp hv (ε / 2) half
  Hint (strict := true) "先交出已知的构造。每个 ?_ 都会成为一个仍需证明的目标。输入 `refine ⟨max {A} {B}, ?_⟩`。"
  refine ⟨max A B, ?_⟩
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro n hn`。"
  intro n hn
  Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have h₁ := {hA} {n} (le_trans (le_max_left _ _) {hn})`。"
  have h₁ := hA n (le_trans (le_max_left _ _) hn)
  Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have h₂ := {hB} {n} (le_trans (le_max_right _ _) {hn})`。"
  have h₂ := hB n (le_trans (le_max_right _ _) hn)
  Hint (strict := true) "把目标换成按定义等价的写法，使下一条规则的输入或输出容易辨认。输入 `change dist (u {n} + v {n}) (a + b) < {ε}`。"
  change dist (u n + v n) (a + b) < ε
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [Real.dist_eq] at *`。"
  rw [Real.dist_eq] at *
  Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have rearranged : u {n} + v {n} - (a + b) = (u {n} - a) + (v {n} - b) := by ring`。"
  have rearranged : u n + v n - (a + b) = (u n - a) + (v n - b) := by ring
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [{rearranged}]`。"
  rw [rearranged]
  Hint (strict := true) "把当前目标与已有的线性等式、不等式一起比较。若额外提供了事实，放在方括号内。输入 `linarith [abs_add_le (u {n} - a) (v {n} - b)]`。"
  linarith [abs_add_le (u n - a) (v n - b)]

Conclusion "max A B 让两个原本独立的估计在同一项上成立。"

/-- max A B 取两个下标中较大的一个。 -/
DefinitionDoc Max.max as "Max.max" in "极限与微积分"
NewDefinition Max.max

/-- 左侧下标不超过两个下标的最大值。 -/
TheoremDoc le_max_left as "le_max_left" in "极限与级数"

/-- 右侧下标不超过两个下标的最大值。 -/
TheoremDoc le_max_right as "le_max_right" in "极限与级数"
NewTheorem le_max_left le_max_right
