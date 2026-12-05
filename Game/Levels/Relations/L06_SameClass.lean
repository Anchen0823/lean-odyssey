import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Relations"
Level 6
Title "怎样判定同一个类"
Introduction "两份档案分别以 x、y 为代表元。管理员想知道：判断它们是否属于同一个等价类，能不能改为检查它们与每个 z 的关系是否一致？\n\n目标是一个双向等价。正向用 x 与 y 的等价关系搬运任意 z 的关系证明；反向则要从全称条件中挑出一个合适的 z。"

Statement (α : Type) (R : α → α → Prop) (hR : Equivalence R) (x y : α) : R x y ↔ ∀ z, R x z ↔ R y z := by
  Hint "正向任取 z，再拆开 ↔。从 R x z 得到 R y z 时，要先反转 R x y。反向考虑 z = y。"
  Hint (hidden := true) "若反向假设名为 all，则 `all y` 给出 R x y ↔ R y y。用 `.mpr` 和 `hR.refl y` 得到目标。"
  constructor
  · intro h z
    constructor
    · intro hx
      exact hR.trans (hR.symm h) hx
    · intro hy
      exact hR.trans h hy
  · intro all
    exact (all y).mpr (hR.refl y)

Conclusion "等价类可以由任意成员代表。反向证明只要选 z = y，就能利用自反性恢复 R x y；不必枚举全部元素。"
