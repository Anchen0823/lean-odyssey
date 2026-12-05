import Game.Metadata
import Lean

World "Quantifiers"
Level 4
Title "全称量词与合取"
Introduction "两条检查规则 P、Q 都必须对每艘船成立。档案员想将逐船的两项联合记录拆成两份完整清单，并能反过来合并。\n\n左侧是「每个 x 同时满足 P、Q」，右侧是「所有 x 满足 P，而且所有 x 满足 Q」。先观察量词与合取的位置。"

Statement (α : Type) (P Q : α → Prop) : (∀ x, P x ∧ Q x) ↔ (∀ x, P x) ∧ (∀ x, Q x) := by
  Hint "正向把结论的合取拆开，每一支任选 x；反向则先拿到两条全称证明，再任选 x。"
  Hint (hidden := true) "如果正向假设是 h，使用 `(h x).1` 和 `(h x).2`。反向可构造 `⟨h.1 x, h.2 x⟩`。"
  constructor
  · intro h
    constructor
    · intro x
      exact (h x).1
    · intro x
      exact (h x).2
  · intro h x
    exact ⟨h.1 x, h.2 x⟩

Conclusion "全称量词可以在合取上拆分。正向分别提取每个点的两项；反向要在同一个 x 处取得两份证据并配对。"
