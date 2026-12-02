import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Odyssey

/-- Number of objects on the right incident with the given left object. -/
def degree {α β : Type*} [Fintype β] (R : α → β → Prop) [∀ a b, Decidable (R a b)]
    (a : α) : ℕ := (Finset.univ.filter (R a)).card

end Odyssey
