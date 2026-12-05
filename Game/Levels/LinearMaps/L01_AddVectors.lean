import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.LinearMap.Prod

World "LinearMaps"
Level 1
Title "线性映射保持向量加法"
Introduction "高塔的测量系统把平面位置转换成一个实数读数。工程师给出 `f : (ℝ × ℝ) →ₗ[ℝ] ℝ`，其中箭头左侧是输入空间，右侧是输出空间，方括号内的 ℝ 是标量域。\n\n普通函数不一定保持加法，但线性映射的类型已经包含保持加法与数乘的证明。先从向量加法开始验证。"

Statement (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (u v : ℝ × ℝ) : f (u + v) = f u + f v := by
  Hint "目标是 f (u + v) = f u + f v。f 已经是线性映射，需要使用它的哪条保持性质？"
  Hint (hidden := true) "`exact map_add f u v`。"
  exact map_add f u v

Conclusion "线性映射不只是函数，还附带了它的线性性质。`map_add` 直接读取保持加法的证据，无需知道 f 的坐标公式。"

/-- 对可加映射，map_add f u v 将 f (u+v) 拆成两项。 -/
TheoremDoc map_add as "map_add" in "线性代数与矩阵"
NewTheorem map_add
/-- V →ₗ[R] W 表示带加法律和数乘相容性的线性映射。 -/
DefinitionDoc LinearMap as "LinearMap（线性映射）" in "线性代数与矩阵"
NewDefinition LinearMap
