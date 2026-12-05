import Game.Metadata

World "Natural"
Level 4
Title "两步之后"
Introduction "继续前行，记录员把一段行程多记了两步。无论先合并路程还是最后再走两步，都该到达同一地点。\n\n这里的 2 是一个具体数字，可以按加法定义展开两次。"

Statement (a b : Nat) : a + (b + 2) = (a + b) + 2 := by
  Hint "两边都可以看成在 a + b 之后取两次后继。"
  Hint (hidden := true) "尝试用 `rfl` 让 Lean 自动计算。"
  rfl

Conclusion "两段记录一致。遇到具体的右侧参数时，定义化简可能足够；右侧参数是任意变量时，则往往需要归纳。"
