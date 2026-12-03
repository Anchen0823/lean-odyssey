import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Functions"
Level 5
Title "为复合寻找原像"
Introduction "沿着目标值逆向寻找两次原像。"

Statement (f g : Nat → Nat) (hf : Function.Surjective f) (hg : Function.Surjective g) : Function.Surjective (g ∘ f) := by
  Hint "先对外层 g 使用满射性，再给得到的中间值寻找 f 的原像。"
  Hint (hidden := true) "用 congrArg g hx 运输中间值的等式，再与 hy 连接。"
  intro z
  rcases hg z with ⟨y, hy⟩
  rcases hf y with ⟨x, hx⟩
  exact ⟨x, Eq.trans (congrArg g hx) hy⟩

Conclusion "中间值把两个存在证明连接起来。"

/-- 将 x = y 与 y = z 串成 x = z。 -/
TheoremDoc Eq.trans as "Eq.trans" in "逻辑与等式"
NewTheorem Eq.trans
