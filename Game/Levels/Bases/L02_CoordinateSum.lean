import Game.Metadata
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

World "Bases"
Level 2
Title "坐标函数读取和向量"
Introduction "两次位移 x、y 叠加成一次总位移。工程师希望只用它们各自的第 i 个坐标，计算总位移的同一坐标。\n\n`b.repr` 是线性等价，将向量转成坐标表示，因此它保持加法。有限支撑的坐标函数相加时，每个位置分别相加。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) (x y : V) (i : Fin n) : b.repr (x+y) i = b.repr x i + b.repr y i := by
  Hint "先对 `b.repr (x+y)` 使用 `map_add`，再看第 i 个坐标。"
  Hint (hidden := true) "`rw [map_add]` 后，坐标函数的加法按定义逐点进行；剩余目标可以用 `rfl`。"
  rw [map_add]
  rfl

Conclusion "坐标读取是线性的。向量相加时，所有坐标按位置相加；不必先在抽象空间中展开具体向量。"
