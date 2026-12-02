import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 4
Title "按两种输入拆解规则"
Introduction "将处理 P 或 Q 的函数拆成两个处理单独输入的函数，并反向组合。"

Statement (P Q R : Prop) : ((P ∨ Q) → R) ↔ ((P → R) ∧ (Q → R)) := by
  Hint "正向构造合取，反向分析析取。"
  Hint (hidden := true) "Or.elim 的后两个参数分别是两个分支的证明。"
  constructor
  · intro f
    exact ⟨fun p => f (Or.inl p), fun q => f (Or.inr q)⟩
  · intro h pq
    exact Or.elim pq h.1 h.2

Conclusion "这就是按输入分类讨论的逻辑形式。"

/-- 分别处理左右两个分支，从析取中得到同一结论。 -/
TheoremDoc Or.elim as "Or.elim" in "可判定性与逻辑"
NewTheorem Or.elim
