import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70353_aux

def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [2, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 9]⟩,
     ⟨.not, [13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_70353_aux

theorem PEqualNP.Outside.L_meta_70353 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15895584 (5 * i.val + j.val)) C) := by
  let C := PEqualNP.Outside.L_meta_70353_aux.circuit
  refine ⟨C, ?_, ?_, by decide, by decide +kernel⟩
  · simp [C, PEqualNP.Outside.L_meta_70353_aux.circuit, PEqualNP.MetaComplexity.FanInTwo]
  · intro j hj
    change j < 8 at hj
    interval_cases j <;>
      simp [C, PEqualNP.Outside.L_meta_70353_aux.circuit, PEqualNP.MetaComplexity.NestedCover.gateAt]

