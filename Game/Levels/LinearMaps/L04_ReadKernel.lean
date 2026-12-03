import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.Prod

World "LinearMaps"
Level 4
Title "读出核的成员条件"
Introduction "将子空间中的成员关系翻译为一个具体方程。\n\n`change f v = 0` 适用于当前目标按定义就是 `f v = 0` 的情形。新写法必须和原目标按定义相同，例如属于核与被映到零。\n\n相关练习：[比较线性组合的像](../linearmaps/3)。"

Statement (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (v : ℝ × ℝ) : v ∈ LinearMap.ker f ↔ f v = 0 := by
  Hint "观察目标两边分别位于输入空间还是输出空间。输入 `change f v = 0 ↔ f v = 0`。"
  Hint (hidden := true) "LinearMap.mem_ker 给出两种表述之间的等价。"
  change f v = 0 ↔ f v = 0
  Hint (strict := true) "让 Lean 直接按定义计算等式两边。如果它们算成同一项，这个目标就完成了。输入 `rfl`。"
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
