import Game.Metadata
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

World "RingCharacteristic"
Level 4
Title "合成特征中的零因子"
Introduction "维修师在 `ZMod 6` 中发现了与普通整数不同的现象：两个非零元素的乘积可能为零。\n\n本关要构造两个具体环元素，并同时验证它们各自非零、乘积为零。这样的元素称为零因子。"

Statement : ∃ a b : ZMod 6, a≠0 ∧ b≠0 ∧ a*b=0 := by
  Hint "考虑将模数 6 分解成两个小于 6 的非平凡因子。"
  Hint (hidden := true) "选择 2 与 3，三个具体条件均可用 `decide` 核验。"
  exact ⟨2,3,by decide,by decide,by decide⟩

Conclusion "模 6 中的 2 和 3 都非零，但乘积代表 6，也就是零。合数模环可以具有零因子，不能机械套用整数上的零积判据。"
