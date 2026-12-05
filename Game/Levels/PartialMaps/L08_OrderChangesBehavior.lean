import Game.Metadata
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Basic

World "PartialMaps"
Level 8
Title "挑战：交换阶段会改变结果"
Introduction "工程师误将组合的结合律理解为可以随意交换两个阶段。他需要一个反例说明，即使两个阶段各自都能成功，顺序变化也可能让某次计算从成功变为失败。\n\n这是独立挑战。请构造两个 Bool 上的部分函数及一个输入，核验题面中的全部成功与失败条件。"

Statement : ∃ (f g : Bool → Option Bool) (x : Bool), (∃ z, (f x).bind g=some z) ∧ (g x).bind f=none ∧ (∃ y, f y ≠ none) ∧ ∃ y, g y ≠ none := by
  refine ⟨fun b => if b then none else some true,fun _ => some true,false,?_,?_,?_,?_⟩
  · exact ⟨true,rfl⟩
  · rfl
  · exact ⟨false,by decide⟩
  · exact ⟨true,by decide⟩

Conclusion "一个阶段可以产生恰好让另一个阶段失败的值。由于输入条件随中间状态而变，交换执行顺序不仅可能改变输出，还可能改变计算是否成功。"
