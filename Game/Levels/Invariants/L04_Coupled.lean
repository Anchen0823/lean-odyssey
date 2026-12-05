import Game.Metadata

World "Invariants"
Level 4
Title "两个性质一起归纳"
Introduction "两台指示灯互相联动：下一天的 P 由今天的 Q 保证，下一天的 Q 则由今天的 P 保证。起始时两项性质都成立。\n\n如果只对 P 归纳，后继步骤可能缺少 Q。将归纳命题加强为 `P n ∧ Q n`，让每个归纳步骤同时携带两项信息。"

namespace CoupledInduction
-- The inventory scanner resolves names without the local proof context. Shadow
-- Mathlib's square theorem here so the published hypothesis sq stays usable.
private abbrev sq (P Q : Nat → Prop) := ∀ k, P k → Q (k + 1)

Statement (P Q : Nat → Prop) (hp : P 0) (hq : Q 0) (sp : ∀ k, Q k → P (k + 1)) (sq : ∀ k, P k → Q (k + 1)) (n : Nat) : P n ∧ Q n := by
  Hint "对 n 归纳，注意 ih 包含两个性质。零分支由 hp、hq 组成；后继分支需要交叉使用两项。"
  Hint (hidden := true) "若归纳假设名为 ih，后继分支可构造 `⟨sp k ih.2, sq k ih.1⟩`。"
  induction n with
  | zero => exact ⟨hp, hq⟩
  | succ k ih =>
    Hint "sp 需要第 k 步的 Q，sq 需要第 k 步的 P。从归纳假设中分别取出相应的一项。"
    exact ⟨sp k ih.2, sq k ih.1⟩

end CoupledInduction
-- Statement creates its theorem relative to the enclosing namespace.
alias MyGame.Invariants.level4 := CoupledInduction.MyGame.Invariants.level4

Conclusion "加强归纳命题并不是额外增加假设，而是主动保留下一步需要的信息。这个技巧尤其适合相互依赖的递推和程序状态。"
