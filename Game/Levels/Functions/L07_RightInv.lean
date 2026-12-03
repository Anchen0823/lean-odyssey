import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Functions"
Level 7
Title "右逆推出满射"
Introduction "为每个 y 写出一个明确的原像。\n\n相关练习：[左逆推出单射](../functions/6)。"

Statement (f g : Nat → Nat) (h : ∀ y, f (g y) = y) : Function.Surjective f := by
  Hint "如果先对 y 应用 g，再应用 f，假设给出了什么？输入 `intro y`。"
  Hint (hidden := true) "使用见证 g y，剩下的等式由 h y 提供。"
  intro y
  Hint (strict := true) "目标需要一份由几部分组成的证据。按目标的顺序把它们放进尖括号，用逗号隔开。"
  Hint (strict := true) (hidden := true) "输入 `exact ⟨g {y}, h {y}⟩`。"
  exact ⟨g y, h y⟩

Conclusion "右逆是一个帮我们选择原像的函数。"
