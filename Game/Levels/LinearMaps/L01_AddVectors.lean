import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.Prod

World "LinearMaps"
Level 1
Title "线性映射保持向量加法"
Introduction "读懂 (ℝ × ℝ) →ₗ[ℝ] ℝ 的定义域、标量域和值域，验证加法规律。"

Statement (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (u v : ℝ × ℝ) : f (u + v) = f u + f v := by
  Hint "f 已经携带线性证明，可以直接取用加法律。"
  Hint (hidden := true) "→ₗ[ℝ] 标出标量环，map_add f u v 给出加法律。"
  exact map_add f u v

Conclusion "把线性映射打包进类型后，每次使用它都可以取出相应的保持性质。"

/-- 对可加映射，map_add f u v 将 f (u+v) 拆成两项。 -/
TheoremDoc map_add as "map_add" in "线性代数与矩阵"
NewTheorem map_add
/-- V →ₗ[R] W 表示带加法律和数乘相容性的线性映射。 -/
DefinitionDoc LinearMap as "LinearMap（线性映射）" in "线性代数与矩阵"
NewDefinition LinearMap
