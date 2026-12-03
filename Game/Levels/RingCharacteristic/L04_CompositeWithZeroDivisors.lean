import Game.Metadata
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

World "RingCharacteristic"
Level 4
Title "合成特征中的零因子"
Introduction "在模六的环中找出两个都非零、乘积却等于零的元素。\n\n相关练习：[从一次零等式排除特征](../ringcharacteristic/3)。"

Statement : ∃ a b : ZMod 6, a≠0 ∧ b≠0 ∧ a*b=0 := by
  Hint "尝试取六的两个非平凡因子。"
  Hint (hidden := true) "要同时验证乘积与两个非零条件。 输入 `exact ⟨2,3,by decide,by decide,by decide⟩`。"
  exact ⟨2,3,by decide,by decide,by decide⟩

Conclusion "无零因子的假设限制了哪些整数能作为特征。"
