import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Functions"
Level 5
Title "为复合寻找原像"
Introduction "两座站点都能覆盖各自的全部目的地。现在有一份要送到 z 的货物，你需要倒着规划它的起始编号。\n\n先由 g 的满射性找到中间编号 y，再由 f 的满射性找到 x。最后证明这个 x 经过两站确实到达 z。"

Statement (f g : Nat → Nat) (hf : Function.Surjective f) (hg : Function.Surjective g) : Function.Surjective (g ∘ f) := by
  Hint "先 `intro z`。利用 `rcases hg z with ⟨y, hy⟩` 找到 g 的原像，再为 y 寻找 f 的原像。"
  Hint (hidden := true) "若 hx : f x = y、hy : g y = z，`congrArg g hx` 得到 g (f x) = g y，再用 `Eq.trans` 连接到 z。"
  intro z
  rcases hg z with ⟨y, hy⟩
  rcases hf y with ⟨x, hx⟩
  exact ⟨x, Eq.trans (congrArg g hx) hy⟩

Conclusion "你找到了复合函数的一个原像。满射复合的关键是先构造中间见证，再用 `congrArg` 和等式传递将两段路线连接起来。"

/-- 将 x = y 与 y = z 串成 x = z。 -/
TheoremDoc Eq.trans as "Eq.trans" in "逻辑与等式"
NewTheorem Eq.trans
