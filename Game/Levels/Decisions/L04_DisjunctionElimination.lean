import Game.Metadata
import Mathlib.Logic.Function.Basic

World "Decisions"
Level 4
Title "按两种输入拆解规则"
Introduction "将处理 P 或 Q 的函数拆成两个处理单独输入的函数，并反向组合。\n\n相关练习：[通过判定恢复证据](../decisions/3)。"

Statement (P Q R : Prop) : ((P ∨ Q) → R) ↔ ((P → R) ∧ (Q → R)) := by
  Hint "正向构造合取，反向分析析取。输入 `constructor`。"
  Hint (hidden := true) "Or.elim 的后两个参数分别是两个分支的证明。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro f`。"
    intro f
    Hint (strict := true) "这一步可用 `Or.inl`。从 P 的证明构造 P ∨ Q。"
    Hint (strict := true) (hidden := true) "输入 `exact ⟨fun p => {f} (Or.inl p), fun q => {f} (Or.inr q)⟩`。"
    exact ⟨fun p => f (Or.inl p), fun q => f (Or.inr q)⟩
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h pq`。"
    intro h pq
    Hint (strict := true) "这一步可用 `Or.elim`。分别处理左右两个分支，从析取中得到同一结论。"
    Hint (strict := true) (hidden := true) "输入 `exact Or.elim {pq} {h}.1 {h}.2`。"
    exact Or.elim pq h.1 h.2

Conclusion "这就是按输入分类讨论的逻辑形式。"

/-- 分别处理左右两个分支，从析取中得到同一结论。 -/
TheoremDoc Or.elim as "Or.elim" in "逻辑与等式"
NewTheorem Or.elim
