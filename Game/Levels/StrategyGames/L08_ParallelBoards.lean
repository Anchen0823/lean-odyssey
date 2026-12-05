import Game.Metadata
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

World "StrategyGames"
Level 8
Title "挑战：同时赢两张收益表"
Introduction "先手为两张布尔收益表各选一个行动，随后对手分别选择应答。证明两张表能同时总获胜，当且仅当它们各自都能总获胜。\n\n两张表各有先手选择和对手应答。检查同时获胜时两张表能否各自满足要求。 需要回看相关练习时，可打开[从各行的反应组装对手策略](../strategygames/7)。"

Statement (p q : Bool → Bool → Prop) : (∃ ab : Bool × Bool, ∀ cd : Bool × Bool, p ab.1 cd.1 ∧ q ab.2 cd.2) ↔ (∃ a, ∀ c, p a c) ∧ ∃ b, ∀ d, q b d := by
  constructor
  · rintro ⟨⟨a,b⟩,all⟩
    exact ⟨⟨a,fun c => (all (c,false)).1⟩,⟨b,fun d => (all (false,d)).2⟩⟩
  · rintro ⟨⟨a,h⟩,⟨b,k⟩⟩
    exact ⟨(a,b),fun cd => ⟨h cd.1,k cd.2⟩⟩

Conclusion "积策略的投影和组合都能显式写出，固定的占位应答只用于未观察的另一张表。"
