import MonopoleEquations.ConnectionsAndCurvature.TransitionCompositionPotential
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TransitionComposition
variable {r s : ℕ}

def starCLM : SpinGaugeMonoid r s →L[ℝ] SpinGaugeMonoid r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c k => Prod.ext (by ext <;> simp) (Prod.ext (by ext <;> simp)
      (Prod.ext (funext fun a => by ext <;> simp) (funext fun b => by apply Complex.ext <;> simp))) }

section
variable [Fact LeftRightMulIsDoubleCover]
variable {e e' : Frame} {U U' : Set RealFourSpace} {ψ χ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s}

theorem fderiv_inverse_comp_fderiv_eq_id (h : IsTransition e U e' U' ψ k) (hχ : ContDiffOn ℝ ∞ χ U') (hm : Set.MapsTo χ U' U)
    (hid : ∀ y ∈ U', ψ (χ y) = y) {y : RealFourSpace} (hy : y ∈ U') :
    fderiv ℝ χ y ∘L fderiv ℝ ψ (χ y) = ContinuousLinearMap.id ℝ RealFourSpace := by
  have hz := hm hy
  have hψd : DifferentiableAt ℝ ψ (χ y) := h.isLocalIsometry.source_smoothOn.differentiableAt h.isLocalIsometry.contDiffOn hz
  have hχd : DifferentiableAt ℝ χ y := h.isLocalIsometry.target_smoothOn.differentiableAt hχ hy
  have hev : (ψ ∘ χ) =ᶠ[𝓝 y] id :=
    Filter.mem_of_superset (h.isLocalIsometry.target_smoothOn.isOpen.mem_nhds hy) fun y hy => hid y hy
  have hd : fderiv ℝ ψ (χ y) ∘L fderiv ℝ χ y = ContinuousLinearMap.id ℝ RealFourSpace := by
    rw [← fderiv_comp y hψd hχd, hev.fderiv_eq, fderiv_id]
  have h1 : ((fderiv ℝ ψ (χ y) : RealFourSpace →ₗ[ℝ] RealFourSpace) * (fderiv ℝ χ y : RealFourSpace →ₗ[ℝ] RealFourSpace)) = 1 := by
    refine LinearMap.ext fun v => ?_; exact congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L v) hd
  have h2 : ((fderiv ℝ χ y : RealFourSpace →ₗ[ℝ] RealFourSpace) * (fderiv ℝ ψ (χ y) : RealFourSpace →ₗ[ℝ] RealFourSpace)) = 1 := mul_eq_one_comm.1 h1
  exact ContinuousLinearMap.ext fun v => congrArg (fun L : RealFourSpace →ₗ[ℝ] RealFourSpace => L v) h2

theorem norm_frameChange_inverse_apply (h : IsTransition e U e' U' ψ k) (hm : Set.MapsTo χ U' U) :
    ∀ y ∈ U', ∀ v, ‖SpinGaugeMonoid.frameChange (fun y => star (k (χ y))) y v‖ = ‖v‖ := by
  intro y hy v
  have hu := h.mem_unitary _ (hm hy)
  have hOinv : SpinGaugeMonoid.frameChange (fun y => star (k (χ y))) y = leftRightMulCLM (k (χ y)).1 (k (χ y)).2.1 := by
    unfold SpinGaugeMonoid.frameChange; simp only [Prod.fst_star, Prod.snd_star, star_star]
  rw [hOinv]
  exact ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 _ _ (norm_fst_eq_one_of_mem_unitary hu) (norm_snd_eq_one_of_mem_unitary hu)).1 v

theorem fderiv_inverse_comp_frame_eq (h : IsTransition e U e' U' ψ k) (hχ : ContDiffOn ℝ ∞ χ U') (hm : Set.MapsTo χ U' U)
    (hid : ∀ y ∈ U', ψ (χ y) = y) :
    ∀ y ∈ U', fderiv ℝ χ y ∘L e' y = e (χ y) ∘L SpinGaugeMonoid.frameChange (fun y => star (k (χ y))) y := by
  intro y hy
  have hz := hm hy
  have hu := h.mem_unitary _ hz
  have heq := h.isLocalIsometry.fderiv_comp_frame_eq _ hz
  rw [hid y hy] at heq
  have hOinv : SpinGaugeMonoid.frameChange (fun y => star (k (χ y))) y = leftRightMulCLM (k (χ y)).1 (k (χ y)).2.1 := by
    unfold SpinGaugeMonoid.frameChange; simp only [Prod.fst_star, Prod.snd_star, star_star]
  have hOO : SpinGaugeMonoid.frameChange k (χ y) ∘L leftRightMulCLM (k (χ y)).1 (k (χ y)).2.1 = ContinuousLinearMap.id ℝ RealFourSpace := by
    have h0 := leftRightMulCLM_star_mul_self (star_fst_mul_fst_of_mem_unitary hu).1 (star_snd_fst_mul_snd_fst_of_mem_unitary hu).1
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] at h0
    exact h0
  have key : fderiv ℝ χ y ∘L (e' y ∘L SpinGaugeMonoid.frameChange k (χ y)) = e (χ y) := by
    rw [← heq, ← ContinuousLinearMap.comp_assoc, fderiv_inverse_comp_fderiv_eq_id h hχ hm hid hy,
      ContinuousLinearMap.id_comp]
  rw [hOinv, ← key, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hOO,
    ContinuousLinearMap.comp_id]

theorem contDiffOn_inverse_transition (h : IsTransition e U e' U' ψ k) (hχ : ContDiffOn ℝ ∞ χ U') (hm : Set.MapsTo χ U' U) :
    ContDiffOn ℝ ∞ (fun y => star (k (χ y))) U' :=
  starCLM.contDiff.comp_contDiffOn (h.contDiffOn.comp hχ hm)

theorem isTransition_inverse (h : IsTransition e U e' U' ψ k) (hχ : ContDiffOn ℝ ∞ χ U') (hm : Set.MapsTo χ U' U)
    (hid : ∀ y ∈ U', ψ (χ y) = y) : IsTransition e' U' e U χ fun y => star (k (χ y)) :=
  ⟨⟨h.isLocalIsometry.target_smoothOn, h.isLocalIsometry.source_smoothOn, hχ, hm, norm_frameChange_inverse_apply h hm, fderiv_inverse_comp_frame_eq h hχ hm hid⟩, contDiffOn_inverse_transition h hχ hm,
    fun _ hy => Unitary.star_mem (h.mem_unitary _ (hm hy))⟩
end

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem positiveAction_mul (hP : P.IsQuaternionicUnitary) (k k' : SpinGaugeMonoid r s) : P.positiveAction (k * k') = P.positiveAction k * P.positiveAction k' := by
  unfold QuaternionicRepresentation.positiveAction
  simp only [Prod.fst_mul, Prod.snd_mul, hP.quaternionMul_mul, hP.groupAction_mul]
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc, ← mul_assoc, hP.groupAction_commute_quaternionMul]

theorem negativeAction_mul (hP : P.IsQuaternionicUnitary) (k k' : SpinGaugeMonoid r s) : P.negativeAction (k * k') = P.negativeAction k * P.negativeAction k' := by
  unfold QuaternionicRepresentation.negativeAction
  simp only [Prod.fst_mul, Prod.snd_mul, hP.quaternionMul_mul, hP.groupAction_mul]
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc, ← mul_assoc, hP.groupAction_commute_quaternionMul]

theorem positiveAction_one (hP : P.IsQuaternionicUnitary) : P.positiveAction 1 = 1 := by
  unfold QuaternionicRepresentation.positiveAction; simp [hP.quaternionMul_one, hP.groupAction_one]

theorem negativeAction_one (hP : P.IsQuaternionicUnitary) : P.negativeAction 1 = 1 := by
  unfold QuaternionicRepresentation.negativeAction; simp [hP.quaternionMul_one, hP.groupAction_one]

variable [Fact LeftRightMulIsDoubleCover]

theorem leftRightMulCLM_star_of_isIneffectiveCentral {z : SpinGaugeMonoid r s} (hz : P.IsIneffectiveCentral z) : leftRightMulCLM (star z.1) (star z.2.1) = 1 := by
  have h := leftRightMulCLM_star_mul_self (star_fst_mul_fst_of_mem_unitary hz.1).1 (star_snd_fst_mul_snd_fst_of_mem_unitary hz.1).1
  rwa [hz.2.2.1, mul_one] at h

theorem gaugePart_commute_of_isIneffectiveCentral {z : SpinGaugeMonoid r s} (hz : P.IsIneffectiveCentral z) (a : GaugeAmbientAlgebra r s) : z.2.2 * a = a * z.2.2 := by
  simpa using congrArg (fun t : SpinGaugeMonoid r s => t.2.2) (hz.2.1 (1, 1, a))

end

end TransitionComposition
end MonopoleEquations
