import Game.Levels.Incidence.L08_CapacityBound
import OdysseyCounting

open Odyssey

World "Incidence"
Level 9
Title "挑战：寻找至少五项任务的工位"
Introduction "十个小组各至少使用九个工位中的四个。证明某个工位至少被五个小组使用。\n\n结论要求存在某个工位达到使用量，单个小组的使用数量描述的是另一侧。 需要回看相关练习时，可打开[行求和与列求和](../incidence/7)。"

Statement (R : Fin 10 → Fin 9 → Prop) [∀ a b, Decidable (R a b)] (h : ∀ a, 4 ≤ degree R a) : ∃ b, 5 ≤ degree (fun b a => R a b) b := by
  by_contra none
  have cap (b : Fin 9) : degree (fun b a => R a b) b ≤ 4 := by
    by_contra big
    exact none ⟨b,by omega⟩
  have count := OdysseyIncidence.capacity R 4 4 h cap
  simp at count

Conclusion "所需至少四十条关联，九个工位若都至多四项就只能容纳三十六条。"
