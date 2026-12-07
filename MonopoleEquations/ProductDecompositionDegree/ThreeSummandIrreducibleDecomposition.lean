import MonopoleEquations.ProductDecompositionDegree.ThreeSummandMomentMap
import MonopoleEquations.GaugeRepresentations.SignFiniteness
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace ThreeSummandRepresentation
open UnitChargeBlockCriterion QuaternionicInvariantSubspace ActionKernel

def bifundamentalEmbedding : (BifundamentalIndex → ℍ) →ₗ[ℝ] BifundamentalTrifundamentalDoubletSpace where
  toFun w := WithLp.toLp 2 (Sum.elim (Sum.elim w 0) 0)
  map_add' x y := by ext1 i; rcases i with (i | i) | i <;> simp
  map_smul' c x := by ext1 i; rcases i with (i | i) | i <;> simp
def fourComponentEmbedding : (Fin 4 → ℍ) →ₗ[ℝ] BifundamentalTrifundamentalDoubletSpace where
  toFun w := WithLp.toLp 2 (Sum.elim (Sum.elim 0 w) 0)
  map_add' x y := by ext1 i; rcases i with (i | i) | i <;> simp
  map_smul' c x := by ext1 i; rcases i with (i | i) | i <;> simp
def doubletEmbedding : (Fin 2 → ℍ) →ₗ[ℝ] BifundamentalTrifundamentalDoubletSpace where
  toFun w := WithLp.toLp 2 (Sum.elim 0 w)
  map_add' x y := by ext1 i; rcases i with (i | i) | i <;> simp
  map_smul' c x := by ext1 i; rcases i with (i | i) | i <;> simp

theorem isIrreducibleOn_blockProj_zero : bifundamentalTrifundamentalDoubletRep.IsIrreducibleOn (connectionBlockProjections 0) :=
  isIrreducibleOn_of_block bifundamentalTrifundamentalDoubletRep (connectionBlockProjections 0) fourComponentEmbedding (fun v m => v (.inl (.inr m)))
    (fun v => by ext1 i; rcases i with (i | i) | i <;> simp [fourComponentEmbedding])
    (fun a w => by ext1 i; rcases i with (i | i) | i <;> simp [fourComponentEmbedding, bifundamentalTrifundamentalDoubletRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply])
    (fun ξ w m => trifundamentalAction (ξ.spComponent 0) (ξ.spComponent 1) (ξ.spComponent 2) w m)
    (fun ξ w => by
      obtain ⟨h1, h2, h3⟩ := bifundamentalTrifundamentalDoubletRep_infinitesimalAction_apply ξ (fourComponentEmbedding w)
      ext1 i; rcases i with (i | i) | i
      · rw [h1]; simpa [fourComponentEmbedding] using bifundamentalAction_zero _ _ _ i
      · rw [h2]; simp [fourComponentEmbedding]
      · rw [h3]; simpa [fourComponentEmbedding] using doubletAction_zero_right _ _ i)
    (fun N hN => submodule_trivial_or_top_of_trifundamentalAction_mem 0 1 2 (by decide) (by decide) (by decide) N hN)

theorem isIrreducibleOn_blockProj_one : bifundamentalTrifundamentalDoubletRep.IsIrreducibleOn (connectionBlockProjections 1) :=
  isIrreducibleOn_of_block bifundamentalTrifundamentalDoubletRep (connectionBlockProjections 1) bifundamentalEmbedding (fun v i => v (.inl (.inl i)))
    (fun v => by ext1 i; rcases i with (i | i) | i <;> simp [bifundamentalEmbedding])
    (fun a w => by ext1 i; rcases i with (i | i) | i <;> simp [bifundamentalEmbedding, bifundamentalTrifundamentalDoubletRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply])
    (fun ξ w i => bifundamentalAction (ξ.spComponent 0) (ξ.spComponent 1) (ξ (.inr 0)) w i)
    (fun ξ w => by
      obtain ⟨h1, h2, h3⟩ := bifundamentalTrifundamentalDoubletRep_infinitesimalAction_apply ξ (bifundamentalEmbedding w)
      ext1 i; rcases i with (i | i) | i
      · rw [h1]; simp [bifundamentalEmbedding]
      · rw [h2]; simpa [bifundamentalEmbedding] using trifundamentalAction_zero_right _ _ _ i
      · rw [h3]; simpa [bifundamentalEmbedding] using doubletAction_zero_right _ _ i)
    (fun N hN => submodule_trivial_or_top_of_bifundamentalAction_mem 0 1 (by decide) 0 N hN)

theorem isIrreducibleOn_blockProj_two : bifundamentalTrifundamentalDoubletRep.IsIrreducibleOn (connectionBlockProjections 2) :=
  isIrreducibleOn_of_block bifundamentalTrifundamentalDoubletRep (connectionBlockProjections 2) doubletEmbedding (fun v a => v (.inr a))
    (fun v => by ext1 i; rcases i with (i | i) | i <;> simp [doubletEmbedding])
    (fun a w => by ext1 i; rcases i with (i | i) | i <;> simp [doubletEmbedding, bifundamentalTrifundamentalDoubletRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply])
    (fun ξ w a => doubletAction (ξ.spComponent 0) (ξ (.inr 1)) w a)
    (fun ξ w => by
      obtain ⟨h1, h2, h3⟩ := bifundamentalTrifundamentalDoubletRep_infinitesimalAction_apply ξ (doubletEmbedding w)
      ext1 i; rcases i with (i | i) | i
      · rw [h1]; simpa [doubletEmbedding] using bifundamentalAction_zero _ _ _ i
      · rw [h2]; simpa [doubletEmbedding] using trifundamentalAction_zero_right _ _ _ i
      · rw [h3]; simp [doubletEmbedding])
    (fun N hN => submodule_trivial_or_top_of_doubletAction_mem 0 1 N hN)

theorem irreducibleDecomposition_connectionBlockProjections : bifundamentalTrifundamentalDoubletRep.IrreducibleDecomposition 3 connectionBlockProjections where
  isEquivariantProjection := isEquivariantProjection_connectionBlockProjections
  sum_eq_one := sum_connectionBlockProjections
  irreducible β N hN := by
    fin_cases β
    · exact isIrreducibleOn_blockProj_zero N hN
    · exact isIrreducibleOn_blockProj_one N hN
    · exact isIrreducibleOn_blockProj_two N hN

theorem finite_unitary_groupAction_eq_one : {g ∈ unitary (GaugeAmbientAlgebra 3 2) | bifundamentalTrifundamentalDoubletRep.groupAction g = 1}.Finite := by
  refine SignFiniteness.finite_of_forall_mem_eq_of_isSign (fun e₁ e₂ => centralElement ![e₁, e₂, e₁ * e₂] ![(e₁ : ℂ), (e₁ : ℂ)]) fun g hg => ?_
  obtain ⟨hu, ha⟩ := hg
  have hu' := (mem_unitary_iff g).1 hu
  rw [show bifundamentalTrifundamentalDoubletRep.groupAction g = QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (blockDiagonal (bifundamentalMatrix (g.1 0) (g.1 1) (g.2 0)) (trifundamentalHalfMatrix (g.1 0) (g.1 1) (g.1 2)))
    (doubletMatrix (g.1 0) (g.2 1))) from rfl, rightMatrixAction_eq_one_iff, blockDiagonal_eq_one_iff, blockDiagonal_eq_one_iff] at ha
  obtain ⟨⟨hR, hA⟩, hX⟩ := ha
  have hres : (g.1, ![g.2 0]) ∈ unitary (GaugeAmbientAlgebra 3 1) := by
    rw [mem_unitary_iff]; exact ⟨hu'.1, fun b => by fin_cases b; simpa using hu'.2 0⟩
  have hact : bifundamentalTrifundamentalRep.groupAction (g.1, ![g.2 0]) = 1 := by
    rw [show bifundamentalTrifundamentalRep.groupAction (g.1, ![g.2 0]) = QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (bifundamentalMatrix (g.1 0) (g.1 1) (g.2 0))
      (trifundamentalHalfMatrix (g.1 0) (g.1 1) (g.1 2))) from rfl, rightMatrixAction_eq_one_iff, blockDiagonal_eq_one_iff]
    exact ⟨hR, hA⟩
  obtain ⟨e₁, e₂, h1, h2, he⟩ := (QuaternionicRepresentationFacts.bifundamentalTrifundamentalRepKernel _ hres).1 hact
  have g0 : g.1 0 = e₁ := by simpa [centralElement] using congrArg (fun h : GaugeAmbientAlgebra 3 1 => h.1 0) he
  have g1 : g.1 1 = e₂ := by simpa [centralElement] using congrArg (fun h : GaugeAmbientAlgebra 3 1 => h.1 1) he
  have g2 : g.1 2 = ((e₁ * e₂ : ℝ) : ℍ) := by simpa [centralElement] using congrArg (fun h : GaugeAmbientAlgebra 3 1 => h.1 2) he
  have z0 : g.2 0 = e₁ := by simpa [centralElement] using congrArg (fun h : GaugeAmbientAlgebra 3 1 => h.2 0) he
  rw [g0] at hX
  have z1 : g.2 1 = e₁ := eq_of_doubletMatrix_eq_one h1 hX
  refine ⟨e₁, e₂, h1, h2, Prod.ext (funext fun a => ?_) (funext fun b => ?_)⟩
  · fin_cases a <;> simp [centralElement, g0, g1, g2]
  · fin_cases b <;> simp [centralElement, z0, z1]

end ThreeSummandRepresentation
end MonopoleEquations
