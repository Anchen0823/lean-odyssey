import Game.Metadata
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

World "StrategyGames"
Level 8
Title "挑战：同时赢两张收益表"
Introduction "竞技场同时摆出两张收益表，先手为两张表各提交一个行动，后手也分别选择应答。先手只有在两张表都获胜时才算成功。\n\n这是独立挑战。请证明存在能够同时保证两张表获胜的组合行动，当且仅当两张表各自存在保证获胜的行动。"

Statement (p q : Bool → Bool → Prop) : (∃ ab : Bool × Bool, ∀ cd : Bool × Bool, p ab.1 cd.1 ∧ q ab.2 cd.2) ↔ (∃ a, ∀ c, p a c) ∧ ∃ b, ∀ d, q b d := by
  constructor
  · rintro ⟨⟨a,b⟩,all⟩
    exact ⟨⟨a,fun c => (all (c,false)).1⟩,⟨b,fun d => (all (false,d)).2⟩⟩
  · rintro ⟨⟨a,h⟩,⟨b,k⟩⟩
    exact ⟨(a,b),fun cd => ⟨h cd.1,k cd.2⟩⟩

Conclusion "组合行动可以投影成两份单独行动；反过来，两份独立证书也能组合成积类型上的证书。正向检查某张表时，另一张表的应答只需选一个固定占位值。"
