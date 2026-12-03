import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.Prod

World "LinearMaps"
Level 4
Title "读出核的成员条件"
Introduction "将子空间中的成员关系翻译为一个具体方程。"

Statement (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (v : ℝ × ℝ) : v ∈ LinearMap.ker f ↔ f v = 0 := by
  Hint "观察目标两边分别位于输入空间还是输出空间。"
  Hint (hidden := true) "LinearMap.mem_ker 给出两种表述之间的等价。"
  change f v = 0 ↔ f v = 0
  rfl

Conclusion "核是定义域中的子空间，零位于值域。"

/-- v 属于线性映射 f 的核，当且仅当 f v = 0。 -/
TheoremDoc LinearMap.mem_ker as "LinearMap.mem_ker" in "线性代数与矩阵"
NewTheorem LinearMap.mem_ker
/-- LinearMap.ker f 是所有映到零的输入向量组成的子模。 -/
DefinitionDoc LinearMap.ker as "ker（核）" in "线性代数与矩阵"
NewDefinition LinearMap.ker

/-- change 将目标换写为定义上相等的表达式，同时保留原有证明义务。 -/
TacticDoc change
NewTactic change
