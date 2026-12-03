import Game.Metadata
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

World "Divisibility"
Level 1
Title "商就是见证"
Introduction "从整除符号还原出一个整数商和一个乘法等式。"

Statement (d k : Int) : d ∣ d * k := by
  Hint "要证明 d ∣ n，可以给出满足 n = d * k 的见证 k。"
  Hint (hidden := true) "提供 k 后剩下 d*k = d*k。"
  exact ⟨k, Eq.refl _⟩

Conclusion "这个定义也适用于零与负整数。"

/-- 对整数，d ∣ a 表示存在整数 k 使 a = d * k。 -/
DefinitionDoc Dvd.dvd as "∣（整除）" in "自然数与整除"
NewDefinition Dvd.dvd
