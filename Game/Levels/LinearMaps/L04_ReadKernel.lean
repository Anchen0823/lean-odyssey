import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.Prod

World "LinearMaps"
Level 4
Title "读出核的成员条件"
Introduction "测量系统的某些输入虽然不为零，输出却是零。工程师把所有这样的输入连同零向量组成的子空间称为 f 的核。\n\n`LinearMap.ker f` 是定义域里的子空间。`v ∈ LinearMap.ker f` 就是说 f v 等于输出空间的零。试着把抽象的成员条件写成具体方程。"

Statement (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (v : ℝ × ℝ) : v ∈ LinearMap.ker f ↔ f v = 0 := by
  Hint "先读出 `v ∈ LinearMap.ker f` 按定义是什么命题。目标的两边是否其实相同？"
  Hint (hidden := true) "可以使用 `change f v = 0 ↔ f v = 0`，然后 `rfl`；也可以查看 `LinearMap.mem_ker`。"
  change f v = 0 ↔ f v = 0
  rfl

Conclusion "核中的向量描述了测量装置无法区分的变化方向。核属于输入空间，而方程右侧的零属于输出空间。"

/-- v 属于线性映射 f 的核，当且仅当 f v = 0。 -/
TheoremDoc LinearMap.mem_ker as "LinearMap.mem_ker" in "线性代数与矩阵"
NewTheorem LinearMap.mem_ker
/-- LinearMap.ker f 是所有映到零的输入向量组成的子模。 -/
DefinitionDoc LinearMap.ker as "ker（核）" in "线性代数与矩阵"
NewDefinition LinearMap.ker

/-- change 将目标换写为定义上相等的表达式，同时保留原有证明义务。 -/
TacticDoc change
NewTactic change
