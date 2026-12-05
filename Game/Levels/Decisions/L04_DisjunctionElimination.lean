import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 4
Title "按两种输入拆解规则"
Introduction "两条不同的通航资格 P、Q 都可以获得同一许可 R。档案员想在一份处理两种资格的规则与两份分别处理的规则之间转换。\n\n左侧函数接收析取证据，右侧合取包含两个函数。拆解时分别把证据包装为析取；组合时判断实际收到的是哪一支。"

Statement (P Q R : Prop) : ((P ∨ Q) → R) ↔ ((P → R) ∧ (Q → R)) := by
  Hint "正向需要分别构造 P → R 与 Q → R；反向需要处理一个 P ∨ Q 的证明。"
  Hint (hidden := true) "正向可用 `fun p => f (Or.inl p)` 与对应右支；反向用 `Or.elim pq h.1 h.2`。"
  constructor
  · intro f
    exact ⟨fun p => f (Or.inl p), fun q => f (Or.inr q)⟩
  · intro h pq
    exact Or.elim pq h.1 h.2

Conclusion "按情况处理输入，可以在一条析取规则与两条分支规则之间自由转换。`Or.elim` 正是将两个分支处理函数组合起来的工具。"

/-- 分别处理左右两个分支，从析取中得到同一结论。 -/
TheoremDoc Or.elim as "Or.elim" in "可判定性与逻辑"
NewTheorem Or.elim
