import Game.Metadata
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Topology

World "Limits"
Level 7
Title "为递减倒数列选阈值"
Introduction "给出一个自然数阈值，使每个后续倒数都落入指定误差内。\n\n`exact_mod_cast h` 帮你把 h 中的整数或自然数比较用于相应的转换后目标。`positivity` 会根据乘积、幂等表达式及已知条件检查正性，可以先在一个正性子目标上单独使用。\n\n相关练习：[把误差预算分给两个数列](../limits/6)。"

Statement : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 (0 : ℝ)) := by
  Hint "用阿基米德性质找一个大于 1 / ε 的自然数。输入 `apply Metric.tendsto_atTop.mpr`。"
  Hint (hidden := true) "div_lt_iff₀ 可将两个分式不等式化为乘法比较。"
  apply Metric.tendsto_atTop.mpr
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro ε he`。"
  intro ε he
  Hint (strict := true) "从已有证明中取出见证和它满足的条件，下一步可以分别引用它们。输入 `obtain ⟨N, hN⟩ := exists_nat_gt (1 / {ε})`。"
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  Hint (strict := true) "先交出已知的构造。每个 ?_ 都会成为一个仍需证明的目标。输入 `refine ⟨{N}, ?_⟩`。"
  refine ⟨N, ?_⟩
  Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro n hn`。"
  intro n hn
  Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。"
  Hint (strict := true) (hidden := true) "输入 `have bound : (1 : ℝ) / {ε} < ({n} : ℝ) + 1 := by have hcast : ({N} : ℝ) ≤ ({n} : ℝ) := by exact_mod_cast {hn}; linarith`。"
  have bound : (1 : ℝ) / ε < (n : ℝ) + 1 := by
    have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  Hint (strict := true) "先给这个中间结论起名。一行执行完，主目标仍在，左栏会多出下一步可用的证据。输入 `have hnpos : 0 < ({n} : ℝ) + 1 := by positivity`。"
  have hnpos : 0 < (n : ℝ) + 1 := by positivity
  Hint (strict := true) "把目标换成按定义等价的写法，使下一条规则的输入或输出容易辨认。输入 `change dist (1 / (({n} : ℝ) + 1)) 0 < {ε}`。"
  change dist (1 / ((n : ℝ) + 1)) 0 < ε
  Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity), div_lt_iff₀ {hnpos}, mul_comm]`。"
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity), div_lt_iff₀ hnpos, mul_comm]
  Hint (strict := true) "这一步可用 `div_lt_iff₀`。分母为正时，可以将严格上界改写为乘法不等式。输入 `exact (div_lt_iff₀ {he}).mp {bound}`。"
  exact (div_lt_iff₀ he).mp bound

Conclusion "阈值可以随 ε 缩小而变大，这正是非恒定数列的情形。"

/-- 在给定实数的右侧选取一个自然数。 -/
TheoremDoc exists_nat_gt as "exists_nat_gt" in "极限与级数"

/-- 沿标准数值类型转换，把已知不等式用于转换后的目标。 -/
TacticDoc exact_mod_cast

/-- 按表达式的结构证明正性或非负性。 -/
TacticDoc positivity
NewTactic exact_mod_cast positivity

/-- 一个数减零等于它自身。 -/
TheoremDoc sub_zero as "sub_zero" in "极限与级数"

/-- 正数的绝对值等于原数。 -/
TheoremDoc abs_of_pos as "abs_of_pos" in "极限与级数"

/-- 分母为正时，可以将严格上界改写为乘法不等式。 -/
TheoremDoc div_lt_iff₀ as "div_lt_iff₀" in "极限与级数"

/-- 交换实数乘积中的因子。 -/
TheoremDoc mul_comm as "mul_comm" in "极限与级数"
NewTheorem exists_nat_gt sub_zero abs_of_pos div_lt_iff₀ mul_comm
