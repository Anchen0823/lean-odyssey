import Game.Metadata
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

open Polynomial Lagrange

World "Interpolation"
Level 4
Title "先合并样本或先插值"
Introduction "两台设备使用同一批采样节点，分别得到数据表 r、t。工程师想先将第一份表按 a 缩放再相加，或者先重建两份多项式再进行相同的线性组合。\n\n在节点集合 s 与位置函数 v 固定时，`interpolate s v` 是从样本数据到多项式的线性映射。"

Statement {F ι : Type*} [Field F] [DecidableEq ι] (s : Finset ι) (v : ι → F) (r t : ι → F) (a : F) : interpolate s v (a • r + t)=a • interpolate s v r + interpolate s v t := by
  Hint "将最外层的数据加法交给 `map_add`，数乘交给 `map_smul`。"
  Hint (hidden := true) "`rw [map_add,map_smul]`。"
  rw [map_add,map_smul]

Conclusion "插值与数据的线性组合相容。可以在重建前合并数据，也可以在线性模型重建后合并多项式。"
