import Game.Metadata
import OdysseySets

open OdysseySets

World "FiberClosure"
Level 8
Title "挑战：补全不总与交集交换"
Introduction "在两个不同的布尔输入上构造观测和两批输入，使先求交再补全与先补全再求交的结果不同。\n\n两种运算顺序都作用在同一批输入和同一个观测上，结果要能被区分。 需要回看相关练习时，可打开[识别已补全的观测条件](../fiberclosure/7)。"

Statement : ∃ (f : Bool → Unit) (s t : Set Bool), fiberHull f (s ∩ t) ≠ fiberHull f s ∩ fiberHull f t := by
  refine ⟨fun _ => (),{false},{true},?_⟩
  intro equal
  have rhs : false ∈ fiberHull (fun _ : Bool => ()) {false} ∩ fiberHull (fun _ : Bool => ()) {true} := ⟨⟨false,rfl,rfl⟩,⟨true,rfl,rfl⟩⟩
  rw [← equal] at rhs
  obtain ⟨y,hy,_⟩ := rhs
  exact Bool.false_ne_true (hy.1.symm.trans hy.2)

Conclusion "两个集合可各自提供不同的见证，但交集中未必有一个共同见证。"
