import Game.Metadata
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

open Polynomial Lagrange

World "Interpolation"
Level 4
Title "先合并样本或先插值"
Introduction "把一份读数乘以系数 a 再加上另一份读数，证明其插值等于两个重建多项式的对应线性组合。\n\n相关练习：[一个样本的重建](../interpolation/3)。"

Statement {F ι : Type*} [Field F] [DecidableEq ι] (s : Finset ι) (v : ι → F) (r t : ι → F) (a : F) : interpolate s v (a • r + t)=a • interpolate s v r + interpolate s v t := by
  Hint "interpolate s v 是从数据表到多项式的线性映射。输入 `rw [map_add,map_smul]`。"
  Hint (hidden := true) "分别应用可加性和齐次性。"
  rw [map_add,map_smul]

Conclusion "多个测量表可以在线性组合前后分别重建。"
