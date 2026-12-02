import Game.Metadata
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

World "Bases"
Level 2
Title "坐标函数读取和向量"
Introduction "先取和向量的表示，再读取其中一个坐标。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (b : Module.Basis (Fin n) K V) (x y : V) (i : Fin n) : b.repr (x+y) i = b.repr x i + b.repr y i := by
  Hint "repr 是线性等价，先用它的加法律。"
  Hint (hidden := true) "map_add 展开后，有限支撑函数的加法逐点计算。"
  rw [map_add]
  rfl

Conclusion "每个坐标都是一个保持加法的观测量。"
