import MonopoleEquations.ProductDecompositionDegree.InterpolationPathProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace ThreeSummandRepresentation
open RepresentationMatrixDeriv MatrixRepresentationCriterion MomentMapComponents

theorem doubletTrifundamentalRep_isQuaternionicUnitary : doubletTrifundamentalRep.IsQuaternionicUnitary := ((isMatrixRepresentation_doubletMatrix 0 0).blockDiagonal (isMatrixRepresentation_trifundamentalHalfMatrix 0 1 2)).ofMatrix_isQuaternionicUnitary
theorem jointTrifundamentalDoubletRep_isQuaternionicUnitary : jointTrifundamentalDoubletRep.IsQuaternionicUnitary := (isMatrixRepresentation_doubletMatrix 0 1).ofMatrix_isQuaternionicUnitary
theorem bifundamentalTrifundamentalDoubletRep_isQuaternionicUnitary : bifundamentalTrifundamentalDoubletRep.IsQuaternionicUnitary := (((isMatrixRepresentation_bifundamentalMatrix 0 1 0).blockDiagonal (isMatrixRepresentation_trifundamentalHalfMatrix 0 1 2)).blockDiagonal (isMatrixRepresentation_doubletMatrix 0 1)).ofMatrix_isQuaternionicUnitary

theorem sum_mul_blockDiagonal_inl_eq_sum {ι κ : Type} [Fintype ι] [Fintype κ] (D : ι → ι → ℍ) (D' : κ → κ → ℍ)
    (v : ι ⊕ κ → ℍ) (i : ι) :
    ∑ j, v j * blockDiagonal D D' (.inl i) j = ∑ j, v (.inl j) * D i j := by
  simp [Fintype.sum_sum_type, blockDiagonal]

theorem sum_mul_blockDiagonal_inr_eq_sum {ι κ : Type} [Fintype ι] [Fintype κ] (D : ι → ι → ℍ) (D' : κ → κ → ℍ)
    (v : ι ⊕ κ → ℍ) (i : κ) :
    ∑ j, v j * blockDiagonal D D' (.inr i) j = ∑ j, v (.inr j) * D' i j := by
  simp [Fintype.sum_sum_type, blockDiagonal]

theorem jointTrifundamentalDoubletRep_infinitesimalAction_apply (ξ : InfinitesimalGaugeAlgebra 3 2) (v : QuaternionInnerProductSpace (Fin 2)) (a : Fin 2) :
    jointTrifundamentalDoubletRep.infinitesimalAction ξ v a = doubletAction (ξ.spComponent 0) (ξ (.inr 1)) (fun b => v b) a := by
  have hM : DifferentiableAt ℝ (fun g : GaugeAmbientAlgebra 3 2 => doubletMatrix (g.1 0) (g.2 1)) 1 :=
    (differentiable_doubletMatrix (differentiable_fst_apply 0) (differentiable_snd_apply 1)).differentiableAt
  have hD : HasDerivAt (fun t : ℝ => (fun g : GaugeAmbientAlgebra 3 2 => doubletMatrix (g.1 0) (g.2 1)) (1 + t • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ))
      (doubletDerivMatrix (ξ.spComponent 0) ⟨0, ξ (.inr 1)⟩) 0 := by
    simp only [one_add_smul_toGaugeAlgebra_fst, one_add_smul_toGaugeAlgebra_snd]; exact hasDerivAt_doubletMatrix _ _
  exact (infinitesimalAction_ofMatrix_apply _ hM ξ _ hD v a).trans (sum_mul_doubletDerivMatrix _ _ (star_spComponent ξ 0) (fun b => v b) a)

theorem doubletTrifundamentalRep_infinitesimalAction_apply (ξ : InfinitesimalGaugeAlgebra 3 1) (v : QuaternionInnerProductSpace (Fin 2 ⊕ Fin 4)) :
    (∀ a, doubletTrifundamentalRep.infinitesimalAction ξ v (.inl a) = doubletAction (ξ.spComponent 0) (ξ (.inr 0)) (fun b => v (.inl b)) a) ∧
    ∀ m, doubletTrifundamentalRep.infinitesimalAction ξ v (.inr m) = trifundamentalAction (ξ.spComponent 0) (ξ.spComponent 1) (ξ.spComponent 2) (fun n => v (.inr n)) m := by
  have hM : DifferentiableAt ℝ (fun g : GaugeAmbientAlgebra 3 1 =>
      blockDiagonal (doubletMatrix (g.1 0) (g.2 0)) (trifundamentalHalfMatrix (g.1 0) (g.1 1) (g.1 2))) 1 :=
    (differentiable_blockDiagonal (differentiable_doubletMatrix (differentiable_fst_apply 0) (differentiable_snd_apply 0))
      (differentiable_trifundamentalHalfMatrix (differentiable_fst_apply 0) (differentiable_fst_apply 1) (differentiable_fst_apply 2))).differentiableAt
  have hD : HasDerivAt (fun t : ℝ => (fun g : GaugeAmbientAlgebra 3 1 =>
      blockDiagonal (doubletMatrix (g.1 0) (g.2 0)) (trifundamentalHalfMatrix (g.1 0) (g.1 1) (g.1 2))) (1 + t • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ))
      (blockDiagonal (doubletDerivMatrix (ξ.spComponent 0) ⟨0, ξ (.inr 0)⟩) (quaternionBlockDerivMatrix (ξ.spComponent 0) (ξ.spComponent 1) (ξ.spComponent 2))) 0 := by
    simp only [one_add_smul_toGaugeAlgebra_fst, one_add_smul_toGaugeAlgebra_snd]; exact hasDerivAt_blockDiagonal _ _ _ _ (hasDerivAt_doubletMatrix _ _) (hasDerivAt_trifundamentalHalfMatrix _ _ _)
  refine ⟨fun a => ?_, fun m => ?_⟩
  · refine (infinitesimalAction_ofMatrix_apply _ hM ξ _ hD v _).trans ?_
    rw [sum_mul_blockDiagonal_inl]
    exact sum_mul_doubletDerivMatrix _ _ (star_spComponent ξ 0) _ a
  · refine (infinitesimalAction_ofMatrix_apply _ hM ξ _ hD v _).trans ?_
    rw [sum_mul_blockDiagonal_inr]
    exact sum_mul_quaternionBlockDerivMatrix _ _ _ (star_spComponent ξ 0) (star_spComponent ξ 2) _ m

theorem bifundamentalTrifundamentalDoubletRep_infinitesimalAction_apply (ξ : InfinitesimalGaugeAlgebra 3 2) (v : BifundamentalTrifundamentalDoubletSpace) :
    (∀ i, bifundamentalTrifundamentalDoubletRep.infinitesimalAction ξ v (.inl (.inl i)) = bifundamentalAction (ξ.spComponent 0) (ξ.spComponent 1) (ξ (.inr 0)) (fun j => v (.inl (.inl j))) i) ∧
    (∀ m, bifundamentalTrifundamentalDoubletRep.infinitesimalAction ξ v (.inl (.inr m)) = trifundamentalAction (ξ.spComponent 0) (ξ.spComponent 1) (ξ.spComponent 2) (fun n => v (.inl (.inr n))) m) ∧
    ∀ a, bifundamentalTrifundamentalDoubletRep.infinitesimalAction ξ v (.inr a) = doubletAction (ξ.spComponent 0) (ξ (.inr 1)) (fun b => v (.inr b)) a := by
  have hM : DifferentiableAt ℝ (fun g : GaugeAmbientAlgebra 3 2 =>
      blockDiagonal (blockDiagonal (bifundamentalMatrix (g.1 0) (g.1 1) (g.2 0)) (trifundamentalHalfMatrix (g.1 0) (g.1 1) (g.1 2))) (doubletMatrix (g.1 0) (g.2 1))) 1 :=
    (differentiable_blockDiagonal (differentiable_blockDiagonal (differentiable_bifundamentalMatrix (differentiable_fst_apply 0) (differentiable_fst_apply 1) (differentiable_snd_apply 0))
      (differentiable_trifundamentalHalfMatrix (differentiable_fst_apply 0) (differentiable_fst_apply 1) (differentiable_fst_apply 2))) (differentiable_doubletMatrix (differentiable_fst_apply 0) (differentiable_snd_apply 1))).differentiableAt
  have hD : HasDerivAt (fun t : ℝ => (fun g : GaugeAmbientAlgebra 3 2 =>
      blockDiagonal (blockDiagonal (bifundamentalMatrix (g.1 0) (g.1 1) (g.2 0)) (trifundamentalHalfMatrix (g.1 0) (g.1 1) (g.1 2))) (doubletMatrix (g.1 0) (g.2 1)))
        (1 + t • InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ))
      (blockDiagonal (blockDiagonal (bifundamentalDerivMatrix (ξ.spComponent 0) (ξ.spComponent 1) ⟨0, ξ (.inr 0)⟩) (quaternionBlockDerivMatrix (ξ.spComponent 0) (ξ.spComponent 1) (ξ.spComponent 2)))
        (doubletDerivMatrix (ξ.spComponent 0) ⟨0, ξ (.inr 1)⟩)) 0 := by
    simp only [one_add_smul_toGaugeAlgebra_fst, one_add_smul_toGaugeAlgebra_snd]
    exact hasDerivAt_blockDiagonal _ _ _ _ (hasDerivAt_blockDiagonal _ _ _ _ (hasDerivAt_bifundamentalMatrix _ _ _) (hasDerivAt_trifundamentalHalfMatrix _ _ _)) (hasDerivAt_doubletMatrix _ _)
  refine ⟨fun i => ?_, fun m => ?_, fun a => ?_⟩
  · refine (infinitesimalAction_ofMatrix_apply _ hM ξ _ hD v _).trans ?_
    rw [sum_mul_blockDiagonal_inl, sum_mul_blockDiagonal_inl_eq_sum]
    exact sum_mul_bifundamentalDerivMatrix _ _ _ (star_spComponent ξ 0) (star_spComponent ξ 1) _ i
  · refine (infinitesimalAction_ofMatrix_apply _ hM ξ _ hD v _).trans ?_
    rw [sum_mul_blockDiagonal_inl, sum_mul_blockDiagonal_inr_eq_sum]
    exact sum_mul_quaternionBlockDerivMatrix _ _ _ (star_spComponent ξ 0) (star_spComponent ξ 2) _ m
  · refine (infinitesimalAction_ofMatrix_apply _ hM ξ _ hD v _).trans ?_
    rw [sum_mul_blockDiagonal_inr]
    exact sum_mul_doubletDerivMatrix _ _ (star_spComponent ξ 0) _ a

end ThreeSummandRepresentation
end MonopoleEquations
