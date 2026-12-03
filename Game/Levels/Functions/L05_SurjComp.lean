import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Functions"
Level 5
Title "为复合寻找原像"
Introduction "沿着目标值逆向寻找两次原像。\n\n要串接两条等式，若 `h₁ : a = b` 且 `h₂ : b = c`，`Eq.trans h₁ h₂` 就证明 `a = c`。若要同时在等式两边算 g，写 `congrArg g h₁`，结果是 `g a = g b`。\n\n相关练习：[为给定的值找原像](../functions/4)。"

Statement (f g : Nat → Nat) (hf : Function.Surjective f) (hg : Function.Surjective g) : Function.Surjective (g ∘ f) := by
  Hint "先对外层 g 使用满射性，再给得到的中间值寻找 f 的原像。输入 `intro z`。"
  Hint (hidden := true) "用 congrArg g hx 运输中间值的等式，再与 hy 连接。"
  intro z
  Hint (strict := true) "把假设拆成可以单独引用的证据。尖括号取出同一份证据的几个部分，竖线分出不同情况。输入 `rcases hg {z} with ⟨y, hy⟩`。"
  rcases hg z with ⟨y, hy⟩
  Hint (strict := true) "把假设拆成可以单独引用的证据。尖括号取出同一份证据的几个部分，竖线分出不同情况。输入 `rcases hf {y} with ⟨x, hx⟩`。"
  rcases hf y with ⟨x, hx⟩
  Hint (strict := true) "这一步可用 `Eq.trans`。将 {x} = {y} 与 {y} = {z} 串成 {x} = {z}。"
  Hint (strict := true) (hidden := true) "输入 `exact ⟨{x}, Eq.trans (congrArg g {hx}) {hy}⟩`。"
  exact ⟨x, Eq.trans (congrArg g hx) hy⟩

Conclusion "中间值把两个存在证明连接起来。"

/-- 将 x = y 与 y = z 串成 x = z。 -/
TheoremDoc Eq.trans as "Eq.trans" in "逻辑与等式"
NewTheorem Eq.trans
