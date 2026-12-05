import Game.Metadata
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

World "Divisibility"
Level 1
Title "商就是见证"
Introduction "矿洞按规格 d 装载物资。档案员用整数 k 表示整箱数量，要求你证明总量 d * k 是 d 的倍数。\n\n`d ∣ a` 表示存在整数 k，使 `a = d * k`。在 Lean 中，证明整除首先是一个构造见证的问题，不是执行一次除法。"

Statement (d k : Int) : d ∣ d * k := by
  Hint "目标 `d ∣ d * k` 展开后是一个存在命题。已有的哪个整数可以作为见证？"
  Hint (hidden := true) "使用 `exact ⟨k, Eq.refl _⟩`，等式部分两边相同。"
  exact ⟨k, Eq.refl _⟩

Conclusion "整除证明需要商与乘法等式，而不是计算一个浮点商。这一定义也涵盖零和负整数。"

/-- 对整数，d ∣ a 表示存在整数 k 使 a = d * k。 -/
DefinitionDoc Dvd.dvd as "∣（整除）" in "自然数与整除"
NewDefinition Dvd.dvd
