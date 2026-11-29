import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75053

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circ : Circuit :=
  { gates := [⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.and, [3, 13]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [11, 16]⟩], output := 17 }

lemma circ_ok : FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Set.mem_insert_iff, Set.mem_singleton_iff]

end PEqualNP.Outside.L_meta_75053

theorem PEqualNP.Outside.L_meta_75053 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32873697 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_75053.circ, PEqualNP.Outside.L_meta_75053.circ_ok, by decide, by decide, by decide⟩
