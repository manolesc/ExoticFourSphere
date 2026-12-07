import MonopoleEquations.GaugeRepresentations.SecondRepUnitRotations
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.GaugeRepresentations.MatrixRepresentationCriterion
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace SecondRepComplexCoordinates

theorem bifundamentalDoubletSecondRep_isQuaternionicUnitary : bifundamentalDoubletSecondRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletSecondRepIsQuaternionicUnitary)

def ofQuaternionPair (g1 g2 : ℍ) : GaugeAmbientAlgebra 2 2 := (![g1, g2], 1)

theorem ofQuaternionPair_mem_unitary {g1 g2 : ℍ} (h1 : ‖g1‖ = 1) (h2 : ‖g2‖ = 1) : ofQuaternionPair g1 g2 ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [mem_unitary_iff]
  refine ⟨fun a => ?_, fun b => ?_⟩
  · fin_cases a <;> simp [ofQuaternionPair, h1, h2]
  · simp [ofQuaternionPair]

theorem groupAction_inl (g : GaugeAmbientAlgebra 2 2) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (a : Fin 2) (k : Fin 3) :
    bifundamentalDoubletSecondRep.groupAction g v (.inl (a, k)) =
      ∑ b, ∑ l, (complexMulMatrix (g.2 0) a b * conjImMatrix (g.1 1) k l) • (v (.inl (b, l)) * star (g.1 0)) := by
  show ∑ j, v j * blockDiagonal _ _ (.inl (a, k)) j = _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [blockDiagonal, bifundamentalMatrix]

theorem groupAction_inr (g : GaugeAmbientAlgebra 2 2) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (b : Fin 2) :
    bifundamentalDoubletSecondRep.groupAction g v (.inr b) = ∑ c, complexMulMatrix (g.2 1) b c • (v (.inr c) * star (g.1 1)) := by
  show ∑ j, v j * blockDiagonal _ _ (.inr b) j = _
  rw [Fintype.sum_sum_type]
  simp [blockDiagonal, doubletMatrix]

theorem groupAction_ofQuaternionPair_one_left_inr (g2 : ℍ) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (b : Fin 2) :
    bifundamentalDoubletSecondRep.groupAction (ofQuaternionPair 1 g2) v (.inr b) = v (.inr b) * star g2 := by
  rw [groupAction_inr]; simp [ofQuaternionPair, complexMulMatrix_one]

theorem groupAction_ofQuaternionPair_one_right_inl (g1 : ℍ) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (a : Fin 2) (k : Fin 3) :
    bifundamentalDoubletSecondRep.groupAction (ofQuaternionPair g1 1) v (.inl (a, k)) = v (.inl (a, k)) * star g1 := by
  rw [groupAction_inl]; simp [ofQuaternionPair, complexMulMatrix_one, conjImMatrix_one, ite_smul]

theorem groupAction_ofQuaternionPair_one_right_inr (g1 : ℍ) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (b : Fin 2) :
    bifundamentalDoubletSecondRep.groupAction (ofQuaternionPair g1 1) v (.inr b) = v (.inr b) := by
  rw [groupAction_inr]; simp [ofQuaternionPair, complexMulMatrix_one]

theorem positiveChargePart_mul_star (y : Fin 2 → ℍ) (g : ℍ) : positiveChargePart (fun b => y b * star g) = (rightMulStarMatrix g).mulVec (positiveChargePart y) := by
  unfold positiveChargePart; rw [← (Fact.out : ComplexCoordsEquivarianceIdentities).1]; congr 1; rw [add_mul, mul_assoc]

theorem negativeChargePart_mul_star (y : Fin 2 → ℍ) (g : ℍ) : negativeChargePart (fun b => y b * star g) = (rightMulStarMatrix g).mulVec (negativeChargePart y) := by
  unfold negativeChargePart; rw [← (Fact.out : ComplexCoordsEquivarianceIdentities).1]; congr 1; rw [sub_mul, mul_assoc]

theorem momentMapPenalty_groupAction {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) :
    momentMapPenalty (bifundamentalDoubletSecondRep.groupAction g v) = momentMapPenalty v := bifundamentalDoubletSecondRep_isQuaternionicUnitary.weightedMomentMapNormSq_groupAction hg _ v

theorem norm_groupAction {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) :
    ‖bifundamentalDoubletSecondRep.groupAction g v‖ = ‖v‖ := bifundamentalDoubletSecondRep_isQuaternionicUnitary.norm_groupAction hg v

theorem quarticCrossInvariant_groupAction [Fact QuarticCrossInvariantProperties] {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) :
    quarticCrossInvariant (bifundamentalDoubletSecondRep.groupAction g v) = quarticCrossInvariant v := (Fact.out : QuarticCrossInvariantProperties).2.2.1 g hg v

theorem momentMapExcess_groupAction {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (Λ : ℝ) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) :
    momentMapExcess Λ (bifundamentalDoubletSecondRep.groupAction g v) = momentMapExcess Λ v := by
  have h1 : ‖g.1 1‖ = 1 := ((mem_unitary_iff g).mp hg).1 1
  have hmu : ∀ k j, bifundamentalDoubletSecondRep.momentMap (bifundamentalDoubletSecondRep.groupAction g v) k (.inl (1, j)) =
      ∑ l, conjImMatrix (g.1 1) j l * bifundamentalDoubletSecondRep.momentMap v k (.inl (1, l)) := by
    intro k j; simp only [QuaternionicRepresentation.momentMap]; rw [bifundamentalDoubletSecondRep_isQuaternionicUnitary.polarizedMomentMap_groupAction hg, InfinitesimalGaugeAlgebra.adjointAction_inl]
  unfold momentMapExcess
  simp only [hmu]
  rw [vectorEntriesSqSum_conjImMatrix_mulVec h1 (fun l => bifundamentalDoubletSecondRep.momentMap v 0 (.inl (1, l))), vectorEntriesSqSum_conjImMatrix_mulVec h1 (fun l => bifundamentalDoubletSecondRep.momentMap v 1 (.inl (1, l))),
    vectorEntriesSqSum_conjImMatrix_mulVec h1 (fun l => bifundamentalDoubletSecondRep.momentMap v 2 (.inl (1, l))), norm_groupAction hg]

end SecondRepComplexCoordinates
end MonopoleEquations
