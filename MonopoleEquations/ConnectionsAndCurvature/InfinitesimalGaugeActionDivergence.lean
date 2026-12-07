import MonopoleEquations.ConnectionsAndCurvature.DeformationOperatorGaugeAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.DeformationComplexExpansion
open MonopoleEquations

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem inner_infinitesimalGaugeAction_add_eq_neg_divergence (P : QuaternionicRepresentation r s V) (hD : CodiffSelfDualIdentities) (t : GaugeFactor r s → ℝ)
    {e : Frame} {A : GaugePotential r s} {Φ : RealFourSpace → V} {ξ : RealFourSpace → InfinitesimalGaugeAlgebra r s} {u : RealFourSpace → OrthogonalSum (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V}
    {x : RealFourSpace} (hξ : DifferentiableAt ℝ ξ x) (hu : DifferentiableAt ℝ u x) :
    ⟪P.infinitesimalGaugeAction e A Φ ξ x, u x⟫ + ⟪ξ x, (P.deformationOperator t e A Φ u x).fst.fst⟫ =
      -divergence e (0 : Connection ℝ) (fun y => WithLp.toLp 2 fun i => ⟪ξ y, (u y).fst i⟫) x := by
  set a : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s) := fun y => (u y).fst with ha_def
  have ha : DifferentiableAt ℝ a x := by
    have := (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).differentiableAt.comp x hu
    exact this
  have hai : ∀ i, DifferentiableAt ℝ (fun y => a y i) x := fun i =>
    (piLpProj (InfinitesimalGaugeAlgebra r s) i).differentiableAt.comp x ha
  have hw : DifferentiableAt ℝ (fun y => WithLp.toLp 2 fun i => ⟪ξ y, a y i⟫ : RealFourSpace → RealFourSpace) x := by
    have : DifferentiableAt ℝ (fun y => fun i : Fin 4 => ⟪ξ y, a y i⟫) x :=
      differentiableAt_pi.2 fun i => hξ.inner ℝ (hai i)
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.differentiableAt.comp x this
  have hR : divergence e (0 : Connection ℝ) (fun y => WithLp.toLp 2 fun i => ⟪ξ y, a y i⟫) x =
      ∑ i, (⟪e.directionalDeriv i ξ x, a x i⟫ + ⟪ξ x, e.directionalDeriv i (fun y => a y i) x⟫ -
        ∑ k, e.connectionCoeff i i k x * ⟪ξ x, a x k⟫) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    show e.directionalDeriv i (fun y => WithLp.toLp 2 fun i => ⟪ξ y, a y i⟫ : RealFourSpace → RealFourSpace) x i +
      (0 : Connection ℝ).cotangentTensor e x i (WithLp.toLp 2 fun i => ⟪ξ x, a x i⟫) i = _
    rw [Frame.directionalDeriv_piLp_apply hw, Connection.cotangentTensor_apply]
    have := Frame.directionalDeriv_inner (e := e) hξ (hai i) i
    simp only [PiLp.toLp_apply] at this ⊢
    rw [this]
    simp [smul_eq_mul] <;> ring
  have hL : ⟪ξ x, divergence e (adjointConnection A) a x⟫ =
      ∑ i, (⟪ξ x, e.directionalDeriv i (fun y => a y i) x⟫ + ⟪ξ x, InfinitesimalGaugeAlgebra.bracket (A x i) (a x i)⟫ -
        ∑ k, e.connectionCoeff i i k x * ⟪ξ x, a x k⟫) := by
    unfold divergence
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show ⟪ξ x, e.directionalDeriv i a x i + (adjointConnection A).cotangentTensor e x i (a x) i⟫ = _
    rw [Frame.directionalDeriv_piLp_apply ha, Connection.cotangentTensor_apply]
    simp [adjointConnection, inner_add_right, inner_sub_right, inner_sum, inner_smul_right] <;> ring
  have hI : ⟪P.infinitesimalGaugeAction e A Φ ξ x, u x⟫ =
      -∑ i, (⟪e.directionalDeriv i ξ x, a x i⟫ + ⟪InfinitesimalGaugeAlgebra.bracket (A x i) (ξ x), a x i⟫) + ⟪P.infinitesimalAction (ξ x) (Φ x), (u x).snd⟫ := by
    simp only [QuaternionicRepresentation.infinitesimalGaugeAction, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
      WithLp.toLp_fst, WithLp.toLp_snd, PiLp.inner_apply, PiLp.neg_apply, covariantDeriv_apply, inner_neg_left,
      covariantDerivAlong, adjointConnection, inner_add_left, Finset.sum_neg_distrib, ha_def]
  have hF : (P.deformationOperator t e A Φ u x).fst.fst = -divergence e (adjointConnection A) a x - P.infinitesimalActionDual (Φ x) (u x).snd := by
    simp only [QuaternionicRepresentation.deformationOperator, QuaternionicRepresentation.zerothOrderDeformation, WithLp.add_fst, WithLp.toLp_fst, (hD.firstOrderOperator_eq_divergence_antisymmetrize _ _ _ x).1]
    rw [sub_eq_add_neg]
  have hsk : ∀ i, ⟪InfinitesimalGaugeAlgebra.bracket (A x i) (ξ x), a x i⟫ = -⟪ξ x, InfinitesimalGaugeAlgebra.bracket (A x i) (a x i)⟫ := fun i =>
    InfinitesimalGaugeAlgebra.inner_bracket_eq_neg_inner_bracket _ _ _
  rw [hI, hF, hR, inner_sub_right, inner_neg_right, inner_infinitesimalActionDual, hL]
  have key : ∑ i, (⟪e.directionalDeriv i ξ x, a x i⟫ + ⟪InfinitesimalGaugeAlgebra.bracket (A x i) (ξ x), a x i⟫) +
      ∑ i, (⟪ξ x, e.directionalDeriv i (fun y => a y i) x⟫ + ⟪ξ x, InfinitesimalGaugeAlgebra.bracket (A x i) (a x i)⟫ -
        ∑ k, e.connectionCoeff i i k x * ⟪ξ x, a x k⟫) =
      ∑ i, (⟪e.directionalDeriv i ξ x, a x i⟫ + ⟪ξ x, e.directionalDeriv i (fun y => a y i) x⟫ -
        ∑ k, e.connectionCoeff i i k x * ⟪ξ x, a x k⟫) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hsk i]; ring
  linarith

end MonopoleEquations.DeformationComplexExpansion
