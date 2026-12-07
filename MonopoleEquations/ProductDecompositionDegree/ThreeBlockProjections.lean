import MonopoleEquations.ProductDecompositionDegree.InterpolationPathProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.BundlePairOrientation.SpinorPairDoubletProjection
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.ThreeBlockProjections
open UnitChargeBlockCriterion SpinorPairIsomorphism RepresentationMatrixDeriv

section
variable {R : Type*} [Ring R]

theorem mul_add_one_sub_mul_eq_of_mul_eq_zero {p q A : R} (hpq : p * q = 0) (hA : Commute p A) :
    (A * p + (1 - p)) * (A * q + (1 - q)) = A * (p + q) + (1 - (p + q)) := by
  calc (A * p + (1 - p)) * (A * q + (1 - q))
      = A * (p * A) * q + A * p - A * (p * q) + A * q - p * A * q + 1 - p - q + p * q := by noncomm_ring
    _ = A * A * (p * q) + A * p - A * (p * q) + A * q - A * (p * q) + 1 - p - q + p * q := by
        rw [hA.eq]; noncomm_ring
    _ = A * (p + q) + (1 - (p + q)) := by rw [hpq]; noncomm_ring

theorem mul_add_one_sub_three_eq_of_sum_eq_one {p₀ p₁ p₂ A : R} (hs : p₀ + p₁ + p₂ = 1) (h0 : p₀ * p₀ = p₀) (h1 : p₁ * p₁ = p₁)
    (h01 : p₀ * p₁ = 0) (h10 : p₁ * p₀ = 0) (hA0 : Commute p₀ A) (hA1 : Commute p₁ A) :
    (A * p₀ + (1 - p₀)) * (A * p₁ + (1 - p₁)) * (A * p₂ + (1 - p₂)) = A := by
  rw [mul_add_one_sub_mul_eq_of_mul_eq_zero h01 hA0]
  have hq : (p₀ + p₁) * (p₀ + p₁) = p₀ + p₁ := by
    rw [add_mul, mul_add, mul_add, h0, h1, h01, h10, add_zero, zero_add]
  exact mul_add_one_sub_mul_add_one_sub_eq_self_of_add_eq_one hs hq (hA0.add_left hA1)
end

section
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

def projFirstSummand : QuaternionInnerProductSpace ((ι ⊕ κ) ⊕ μ) →L[ℝ] QuaternionInnerProductSpace ((ι ⊕ κ) ⊕ μ) :=
  QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (blockDiagonal (fun i j => if i = j then 1 else 0) 0) 0)

def projSecondSummand : QuaternionInnerProductSpace ((ι ⊕ κ) ⊕ μ) →L[ℝ] QuaternionInnerProductSpace ((ι ⊕ κ) ⊕ μ) :=
  QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (blockDiagonal 0 fun i j => if i = j then 1 else 0) 0)
variable (v : QuaternionInnerProductSpace ((ι ⊕ κ) ⊕ μ))
theorem projFirstSummand_apply_inl_inl (i : ι) : projFirstSummand v (.inl (.inl i)) = v (.inl (.inl i)) := by
  simp [projFirstSummand, QuaternionInnerProductSpace.rightMatrixAction_apply, Fintype.sum_sum_type, blockDiagonal]
theorem projFirstSummand_apply_inl_inr (i : κ) : projFirstSummand v (.inl (.inr i)) = 0 := by
  simp [projFirstSummand, QuaternionInnerProductSpace.rightMatrixAction_apply, Fintype.sum_sum_type, blockDiagonal]
theorem projFirstSummand_apply_inr (i : μ) : projFirstSummand v (.inr i) = 0 := by
  simp [projFirstSummand, QuaternionInnerProductSpace.rightMatrixAction_apply, Fintype.sum_sum_type, blockDiagonal]
theorem projSecondSummand_apply_inl_inl (i : ι) : projSecondSummand v (.inl (.inl i)) = 0 := by
  simp [projSecondSummand, QuaternionInnerProductSpace.rightMatrixAction_apply, Fintype.sum_sum_type, blockDiagonal]
theorem projSecondSummand_apply_inl_inr (i : κ) : projSecondSummand v (.inl (.inr i)) = v (.inl (.inr i)) := by
  simp [projSecondSummand, QuaternionInnerProductSpace.rightMatrixAction_apply, Fintype.sum_sum_type, blockDiagonal]
theorem projSecondSummand_apply_inr (i : μ) : projSecondSummand v (.inr i) = 0 := by
  simp [projSecondSummand, QuaternionInnerProductSpace.rightMatrixAction_apply, Fintype.sum_sum_type, blockDiagonal]
theorem projInr_apply_inl_inl (i : ι) : QuaternionInnerProductSpace.projInr v (.inl (.inl i)) = 0 := projInr_apply_inl v _
theorem projInr_apply_inl_inr (i : κ) : QuaternionInnerProductSpace.projInr v (.inl (.inr i)) = 0 := projInr_apply_inl v _
theorem projInr_apply_inr (i : μ) : QuaternionInnerProductSpace.projInr v (.inr i) = v (.inr i) := projInr_inr v _
variable {v}
theorem projFirstSummand_mul_projSecondSummand : (projFirstSummand * projSecondSummand : QuaternionInnerProductSpace ((ι ⊕ κ) ⊕ μ) →L[ℝ] _) = 0 := by
  ext1 v; refine PiLp.ext fun x => ?_
  rcases x with ((x | x) | x) <;> simp [projFirstSummand_apply_inl_inl, projFirstSummand_apply_inl_inr, projFirstSummand_apply_inr, projSecondSummand_apply_inl_inl, projSecondSummand_apply_inl_inr, projSecondSummand_apply_inr]
theorem projSecondSummand_mul_projFirstSummand : (projSecondSummand * projFirstSummand : QuaternionInnerProductSpace ((ι ⊕ κ) ⊕ μ) →L[ℝ] _) = 0 := by
  ext1 v; refine PiLp.ext fun x => ?_
  rcases x with ((x | x) | x) <;> simp [projFirstSummand_apply_inl_inl, projFirstSummand_apply_inl_inr, projFirstSummand_apply_inr, projSecondSummand_apply_inl_inl, projSecondSummand_apply_inl_inr, projSecondSummand_apply_inr]
theorem projInr_mul_projSecondSummand : (QuaternionInnerProductSpace.projInr * projSecondSummand : QuaternionInnerProductSpace ((ι ⊕ κ) ⊕ μ) →L[ℝ] _) = 0 := by
  ext1 v; refine PiLp.ext fun x => ?_
  rcases x with ((x | x) | x) <;> simp [projInr_apply_inl_inl, projInr_apply_inl_inr, projInr_apply_inr, projSecondSummand_apply_inl_inl, projSecondSummand_apply_inl_inr, projSecondSummand_apply_inr]
end

theorem twoScalarBlockProjections_zero : twoScalarBlockProjections 0 = projFirstSummand := rfl
theorem twoScalarBlockProjections_one : twoScalarBlockProjections 1 = projSecondSummand := rfl
theorem connectionBlockProjections_zero : connectionBlockProjections 0 = projSecondSummand := rfl
theorem connectionBlockProjections_one : connectionBlockProjections 1 = projFirstSummand := rfl
theorem connectionBlockProjections_two : connectionBlockProjections 2 = QuaternionInnerProductSpace.projInr := rfl
theorem twoScalarBlockProjections_zero_mul_one : twoScalarBlockProjections 0 * twoScalarBlockProjections 1 = 0 := projFirstSummand_mul_projSecondSummand
theorem twoScalarBlockProjections_one_mul_zero : twoScalarBlockProjections 1 * twoScalarBlockProjections 0 = 0 := projSecondSummand_mul_projFirstSummand
theorem connectionBlockProjections_zero_mul_one : connectionBlockProjections 0 * connectionBlockProjections 1 = 0 := projSecondSummand_mul_projFirstSummand
theorem connectionBlockProjections_one_mul_zero : connectionBlockProjections 1 * connectionBlockProjections 0 = 0 := projFirstSummand_mul_projSecondSummand
theorem connectionBlockProjections_two_mul_zero : connectionBlockProjections 2 * connectionBlockProjections 0 = 0 := projInr_mul_projSecondSummand

theorem connectionBlockProjections_zero_apply_inl_inr (v : BifundamentalTrifundamentalDoubletSpace) (m : Fin 4) : connectionBlockProjections 0 v (.inl (.inr m)) = v (.inl (.inr m)) := projSecondSummand_apply_inl_inr v m
theorem connectionBlockProjections_zero_apply_bifundamental (v : BifundamentalTrifundamentalDoubletSpace) (i : BifundamentalIndex) : connectionBlockProjections 0 v (.inl (.inl i)) = 0 := projSecondSummand_apply_inl_inl v i
theorem connectionBlockProjections_zero_apply_doublet (v : BifundamentalTrifundamentalDoubletSpace) (i : Fin 2) : connectionBlockProjections 0 v (.inr i) = 0 := projSecondSummand_apply_inr v i

theorem infinitesimalAction_apply_trifundamental (ξ : InfinitesimalGaugeAlgebra 3 2) (v : BifundamentalTrifundamentalDoubletSpace) (m : Fin 4) :
    bifundamentalTrifundamentalDoubletRep.infinitesimalAction ξ v (.inl (.inr m)) = trifundamentalAction (ξ.spComponent 0) (ξ.spComponent 1) (ξ.spComponent 2) (fun n => v (.inl (.inr n))) m := by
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
  refine (infinitesimalAction_ofMatrix_apply _ hM ξ _ hD v _).trans ?_
  rw [sum_mul_blockDiagonal_inl]
  refine Eq.trans ?_ (sum_mul_quaternionBlockDerivMatrix _ _ _ (star_spComponent ξ 0) (star_spComponent ξ 2) (fun n => v (.inl (.inr n))) m)
  simp [Fintype.sum_sum_type, blockDiagonal]

theorem isDoubletBlock_connectionBlockProjections_zero (hv : bifundamentalTrifundamentalDoubletRep.IsQuaternionicUnitary) (hblk : bifundamentalTrifundamentalDoubletRep.IsEquivariantProjection (connectionBlockProjections 0)) {j : Fin 3} (hj : GeneratorSqEqNegNormSq 2 j) :
    bifundamentalTrifundamentalDoubletRep.IsDoubletProjection j (connectionBlockProjections 0) where
  idempotent := hblk.1
  commute_quaternionMul := hblk.2.2.1
  commute_groupAction := hblk.2.2.2
  infinitesimalAction_sq_mul_eq_neg_norm_sq w hw := by
    set ρ := bifundamentalTrifundamentalDoubletRep.infinitesimalAction (InfinitesimalGaugeAlgebra.single j w) with hρ
    have hc : connectionBlockProjections 0 * ρ = ρ * connectionBlockProjections 0 := commute_infinitesimalAction_of_commute_groupAction bifundamentalTrifundamentalDoubletRep hv (connectionBlockProjections 0) hblk.2.2.2 (InfinitesimalGaugeAlgebra.single j w)
    have hpp : connectionBlockProjections 0 * (ρ * ρ * connectionBlockProjections 0) = ρ * ρ * connectionBlockProjections 0 := by
      have hcc : Commute (connectionBlockProjections 0) ρ := hc
      have h2 : Commute (connectionBlockProjections 0) (ρ * ρ) := hcc.mul_right hcc
      calc connectionBlockProjections 0 * (ρ * ρ * connectionBlockProjections 0) = (connectionBlockProjections 0 * (ρ * ρ)) * connectionBlockProjections 0 := (mul_assoc _ _ _).symm
        _ = ρ * ρ * connectionBlockProjections 0 * connectionBlockProjections 0 := by rw [h2.eq]
        _ = ρ * ρ * connectionBlockProjections 0 := by rw [mul_assoc (ρ * ρ), hblk.1]
    ext1 v
    rw [← hpp]
    refine PiLp.ext fun x => ?_
    rcases x with ((i | m) | i)
    · simp [connectionBlockProjections_zero_apply_bifundamental]
    · rw [ContinuousLinearMap.mul_apply, connectionBlockProjections_zero_apply_inl_inr]
      simp only [ContinuousLinearMap.mul_apply, hρ, infinitesimalAction_apply_trifundamental]
      rw [hj w hw]
      simp [connectionBlockProjections_zero_apply_inl_inr]
    · simp [connectionBlockProjections_zero_apply_doublet]

section
variable {r s : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem groupAction_mulSingle_mul_eq_of_mul_eq_zero {b : Fin s} {π p : V →L[ℝ] V} (hb : P.IsUnitChargeBlock b π) (h : π * p = 0) (w : ℂ) :
    P.groupAction (1, Pi.mulSingle b w) * p = p := by
  have hJ : P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b)) * p = 0 := by rw [← hb.basisVector_mul_proj, mul_assoc, h, mul_zero]
  rw [hb.groupAction_mulSingle_eq, add_mul, add_mul, sub_mul, one_mul, smul_mul_assoc, smul_mul_assoc, h, hJ, smul_zero,
    smul_zero, sub_zero, add_zero, add_zero]
end

theorem eq_prod_mulSingle (h : GaugeAmbientAlgebra 3 2) : h = GaugeAmbientAlgebra.mulSingle 0 (h.1 0) * GaugeAmbientAlgebra.mulSingle 1 (h.1 1) * GaugeAmbientAlgebra.mulSingle 2 (h.1 2) *
    (((1 : Fin 3 → ℍ), Pi.mulSingle 0 (h.2 0)) * ((1 : Fin 3 → ℍ), Pi.mulSingle 1 (h.2 1))) := by
  refine Prod.ext (funext fun i => ?_) (funext fun b => ?_)
  · fin_cases i <;> simp [GaugeAmbientAlgebra.mulSingle]
  · fin_cases b <;> simp [GaugeAmbientAlgebra.mulSingle]

theorem groupAction_mul_connectionBlockProjections_zero (hv : bifundamentalTrifundamentalDoubletRep.IsQuaternionicUnitary) (hc1 : bifundamentalTrifundamentalDoubletRep.IsUnitChargeBlock 0 (connectionBlockProjections 1)) (hc2 : bifundamentalTrifundamentalDoubletRep.IsUnitChargeBlock 1 (connectionBlockProjections 2))
    (h : GaugeAmbientAlgebra 3 2) : bifundamentalTrifundamentalDoubletRep.groupAction h * connectionBlockProjections 0 = bifundamentalTrifundamentalDoubletRep.groupAction (GaugeAmbientAlgebra.mulSingle 0 (h.1 0)) *
      bifundamentalTrifundamentalDoubletRep.groupAction (GaugeAmbientAlgebra.mulSingle 1 (h.1 1)) * bifundamentalTrifundamentalDoubletRep.groupAction (GaugeAmbientAlgebra.mulSingle 2 (h.1 2)) * connectionBlockProjections 0 := by
  conv_lhs => rw [eq_prod_mulSingle h]
  rw [hv.groupAction_mul, hv.groupAction_mul, hv.groupAction_mul, hv.groupAction_mul, mul_assoc _ (bifundamentalTrifundamentalDoubletRep.groupAction _ * bifundamentalTrifundamentalDoubletRep.groupAction _) (connectionBlockProjections 0),
    mul_assoc (bifundamentalTrifundamentalDoubletRep.groupAction _) (bifundamentalTrifundamentalDoubletRep.groupAction _) (connectionBlockProjections 0), groupAction_mulSingle_mul_eq_of_mul_eq_zero hc2 connectionBlockProjections_two_mul_zero, groupAction_mulSingle_mul_eq_of_mul_eq_zero hc1 connectionBlockProjections_one_mul_zero]

end MonopoleEquations.ThreeBlockProjections
