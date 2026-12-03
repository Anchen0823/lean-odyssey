import Game.Metadata
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Basic

World "PartialMaps"
Level 8
Title "挑战：交换阶段会改变结果"
Introduction "构造两个从布尔值到可失败布尔值的阶段，二者都可在某个输入成功，但交换执行顺序后，一个组合成功、另一个失败。\n\n两个阶段各自都能成功；区分组合次序时，需要在同一个输入上比较两种结果。 需要回看相关练习时，可打开[同一输入不可能有两个成功终值](../partialmaps/7)。"

Statement : ∃ (f g : Bool → Option Bool) (x : Bool), (∃ z, (f x).bind g=some z) ∧ (g x).bind f=none ∧ (∃ y, f y ≠ none) ∧ ∃ y, g y ≠ none := by
  refine ⟨fun b => if b then none else some true,fun _ => some true,false,?_,?_,?_,?_⟩
  · exact ⟨true,rfl⟩
  · rfl
  · exact ⟨false,by decide⟩
  · exact ⟨true,by decide⟩

Conclusion "结合律只容许重新分组；交换行为顺序可能会改变成功域本身。"
