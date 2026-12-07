import MonopoleEquations.NeckSplicingLimits.LinearizedBubbleTree
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleRescaledLimit
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem eventually_forall_mem_exists_ball_of_isCompact {ι : Type} {l : Filter ι} {Q : Set RealFourSpace} (hQ : IsCompact Q)
    (Pr : ι → Set RealFourSpace → Prop) (h : ∀ x ∈ Q, ∃ ρ > 0, ∀ᶠ n in l, Pr n (ball x ρ)) :
    ∀ᶠ n in l, ∀ y ∈ Q, ∃ x ρ, y ∈ ball x ρ ∧ Pr n (ball x ρ) := by
  choose! ρ hρ hev using h
  obtain ⟨t, htQ, hcov⟩ := hQ.elim_nhds_subcover (fun x => ball x (ρ x))
    (fun x hx => ball_mem_nhds x (hρ x hx))
  have : ∀ᶠ n in l, ∀ x ∈ t, Pr n (ball x (ρ x)) :=
    (Filter.eventually_all_finset t).2 fun x hx => hev x (htQ x hx)
  filter_upwards [this] with n hn y hy
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcov hy)
  exact ⟨x, ρ x, hyx, hn x hxt⟩

theorem IsUnitaryOn.mono {g : RealFourSpace → GaugeAmbientAlgebra r s} {O O' : Set RealFourSpace} (h : IsSmoothUnitaryOn g O) (hO : O' ⊆ O) : IsSmoothUnitaryOn g O' :=
  ⟨h.contDiffOn.mono hO, fun x hx => h.mem_unitary x (hO hx)⟩

theorem norm_groupAction_of_mem_unitary {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (v : V) :
    ‖P.groupAction g v‖ = ‖v‖ := by
  have h1 : ⟪P.groupAction g v, P.groupAction g v⟫ = ⟪v, v⟫ := by
    rw [hP.inner_groupAction_left, ← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul, hg.1,
      hP.groupAction_one, ContinuousLinearMap.one_apply]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  nlinarith [norm_nonneg (P.groupAction g v), norm_nonneg v, sq_nonneg (‖P.groupAction g v‖ - ‖v‖), sq_nonneg (‖P.groupAction g v‖ + ‖v‖)]

theorem norm_quaternionMul_of_norm_eq_one {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {a : ℍ} (ha : ‖a‖ = 1) (v : V) :
    ‖P.quaternionMul a v‖ = ‖v‖ := by
  have hsa : star a * a = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ha]; simp
  have h1 : ⟪P.quaternionMul a v, P.quaternionMul a v⟫ = ⟪v, v⟫ := by
    rw [hP.inner_quaternionMul_left, ← ContinuousLinearMap.mul_apply, ← hP.quaternionMul_mul, hsa, hP.quaternionMul_one,
      ContinuousLinearMap.one_apply]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  nlinarith [norm_nonneg (P.quaternionMul a v), norm_nonneg v, sq_nonneg (‖P.quaternionMul a v‖ - ‖v‖), sq_nonneg (‖P.quaternionMul a v‖ + ‖v‖)]

def zerothOrderAdjointPart (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) : RealFourSpace → V →L[ℝ] V := fun x => ∑ i, P.adjointSymbol i ∘L P.negativeSpinorConnection e A x i

theorem firstOrderOperator_eq_neg_chiralOperatorAdjoint (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (f : RealFourSpace → V) (x : RealFourSpace) :
    firstOrderOperatorWithPotential e P.adjointSymbol (zerothOrderAdjointPart P e A) f x = -P.chiralOperatorAdjoint e A f x := by
  simp only [firstOrderOperatorWithPotential, zerothOrderAdjointPart, QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply, covariantFirstOrderOperator, covariantDerivAlong, neg_neg, map_add, Finset.sum_add_distrib,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]

theorem chiralOperatorAdjoint_smul (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (χ : RealFourSpace → V) (x : RealFourSpace)
    (hχ : DifferentiableAt ℝ χ x) (c : ℝ) : P.chiralOperatorAdjoint e A (c • χ) x = c • P.chiralOperatorAdjoint e A χ x := by
  have h : fderiv ℝ (c • χ) x = c • fderiv ℝ χ x := fderiv_const_smul hχ c
  simp only [QuaternionicRepresentation.chiralOperatorAdjoint, Pi.neg_apply, covariantFirstOrderOperator, covariantDerivAlong, Frame.directionalDeriv, h, Pi.smul_apply, ContinuousLinearMap.smul_apply, map_smul,
    ← smul_add, ← Finset.smul_sum, smul_neg]

end BubbleRescaledLimit
end MonopoleEquations
