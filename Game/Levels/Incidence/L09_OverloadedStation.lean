import Game.Levels.Incidence.L08_CapacityBound
import OdysseyCounting

open Odyssey

World "Incidence"
Level 9
Title "挑战：寻找至少五项任务的工位"
Introduction "十个小组各自至少需要使用九个工位中的四个。调度员希望证明，至少有一个工位会被五个或更多的小组使用。\n\n这是独立挑战。请在不假设具体安排的情况下，构造题面所要求的存在性证明。"

Statement (R : Fin 10 → Fin 9 → Prop) [∀ a b, Decidable (R a b)] (h : ∀ a, 4 ≤ degree R a) : ∃ b, 5 ≤ degree (fun b a => R a b) b := by
  by_contra none
  have cap (b : Fin 9) : degree (fun b a => R a b) b ≤ 4 := by
    by_contra big
    exact none ⟨b,by omega⟩
  have count := OdysseyIncidence.capacity R 4 4 h cap
  simp at count

Conclusion "总需求至少为 40 条关联。若所有工位最多服务四组，则总容量只有 36 条，产生矛盾。因此必有一个工位至少服务五组。"
