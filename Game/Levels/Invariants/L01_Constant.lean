import Game.Metadata

World "Invariants"
Level 1
Title "每一步都保持原值"
Introduction "从相邻两项相等，证明任意一项等于初项。\n\n相关练习：[倍数带来了见证](../natural/8)、[为复合寻找原像](../functions/5)。"

Statement (u : Nat → Nat) (step : ∀ k, u (k + 1) = u k) (n : Nat) : u n = u 0 := by
  Hint "在后继分支，先退回到第 k 项。输入 `induction n`。"
  Hint (hidden := true) "step k 的右侧是 u k，接上归纳假设 ih。"
  induction n with
  | zero =>
    Hint (strict := true) "让 Lean 直接按定义计算等式两边。如果它们算成同一项，这个目标就完成了。输入 `rfl`。"
    rfl
  | succ k ih =>
    Hint (strict := true) "这一步可用 `Eq.trans`。将 x = y 与 y = z 串成 x = z。"
    Hint (strict := true) (hidden := true) "输入 `exact Eq.trans (step {k}) {ih}`。"
    exact Eq.trans (step k) ih

Conclusion "把局部保持的关系沿自然数索引传到所有项。"
