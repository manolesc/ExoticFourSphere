import MonopoleEquations.RadialAndCylinderGauges.FieldGaugeScaledDerivativeBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace FieldGaugeAction
open PlanarFieldEquations

def constGaugeFrameChange (a : GaugeAmbientAlgebra 2 2) : FieldSpace →L[ℝ] FieldSpace := fieldSymmetryAction ((1 : ℍ), (1 : ℍ), a)

theorem isOpen_puncturedPlane : IsOpen puncturedPlane := isOpen_compl_singleton

theorem mk_one_one_mem_unitary_spinGaugeMonoid {a : GaugeAmbientAlgebra 2 2} (ha : a ∈ unitary (GaugeAmbientAlgebra 2 2)) : ((1 : ℍ), (1 : ℍ), a) ∈ unitary (SpinGaugeMonoid 2 2) := by
  rw [Unitary.mem_iff]
  simp [Prod.ext_iff, Unitary.star_mul_self_of_mem ha, Unitary.mul_star_self_of_mem ha]

theorem contDiffOn_derivAlongReal {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℂ → X}
    (hf : ContDiffOn ℝ ∞ f puncturedPlane) : ContDiffOn ℝ ∞ (derivAlongReal f) puncturedPlane :=
  (hf.fderiv_of_isOpen isOpen_puncturedPlane (by simp)).clm_apply contDiffOn_const

theorem contDiffOn_derivAlongImag {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℂ → X}
    (hf : ContDiffOn ℝ ∞ f puncturedPlane) : ContDiffOn ℝ ∞ (derivAlongImag f) puncturedPlane :=
  (hf.fderiv_of_isOpen isOpen_puncturedPlane (by simp)).clm_apply contDiffOn_const

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem fderiv_comp_of_eventuallyEq_mul_right {Γ : GaugeAmbientAlgebra 2 2 → X} (hΓ : Differentiable ℝ Γ) (B : X →L[ℝ] X) {g : ℂ → GaugeAmbientAlgebra 2 2}
    {z : ℂ} (c : GaugeAmbientAlgebra 2 2) (hgd : DifferentiableAt ℝ g z)
    (hev : (fun x => Γ (g x)) =ᶠ[𝓝 z] fun x => B (Γ (g x * c))) (w : ℂ) :
    fderiv ℝ (fun x => Γ (g x)) z w = B (fderiv ℝ Γ (g z * c) (fderiv ℝ g z w * c)) := by
  rw [hev.fderiv_eq]
  have h1 : HasFDerivAt (fun y => g y * c) (((ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)).flip c).comp (fderiv ℝ g z)) z :=
    ((ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)).flip c).hasFDerivAt.comp z hgd.hasFDerivAt
  have h2 : HasFDerivAt Γ (fderiv ℝ Γ (g z * c)) (g z * c) := (hΓ _).hasFDerivAt
  have h3 : HasFDerivAt (fun x => B (Γ (g x * c)))
      (B.comp ((fderiv ℝ Γ (g z * c)).comp (((ContinuousLinearMap.mul ℝ (GaugeAmbientAlgebra 2 2)).flip c).comp (fderiv ℝ g z)))) z := by
    have := B.hasFDerivAt.comp z (h2.comp z h1); exact this
  rw [h3.fderiv]
  rfl

theorem exists_norm_sub_le_of_contDiff_one {Γ : GaugeAmbientAlgebra 2 2 → X} (hΓ : ContDiff ℝ 1 Γ) (R : ℝ) :
    ∃ K, ∀ a b : GaugeAmbientAlgebra 2 2, ‖a‖ ≤ R → ‖b‖ ≤ R → ‖Γ a - Γ b‖ ≤ K * ‖a - b‖ := by
  have hc : Continuous (fderiv ℝ Γ) := hΓ.continuous_fderiv (by simp)
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : GaugeAmbientAlgebra 2 2) R).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨K, fun a b ha hb => ?_⟩
  exact (convex_closedBall (0 : GaugeAmbientAlgebra 2 2) R).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (hΓ.differentiable (by simp)) x) (fun x hx => hK x hx) (by simpa using hb) (by simpa using ha)
end

section
variable [Fact FrameChangeActionProperties]

theorem contDiff_constGaugeFrameChange : ContDiff ℝ ∞ constGaugeFrameChange := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hX, -⟩ :=
    (Fact.out : FrameChangeActionProperties)
  exact hX.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

theorem constGaugeFrameChange_mul {a b : GaugeAmbientAlgebra 2 2} (ha : a ∈ unitary (GaugeAmbientAlgebra 2 2)) (hb : b ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : FieldSpace) :
    constGaugeFrameChange (a * b) v = constGaugeFrameChange a (constGaugeFrameChange b v) := by
  obtain ⟨h1, -⟩ := (Fact.out : FrameChangeActionProperties)
  have := (h1 _ _ (mk_one_one_mem_unitary_spinGaugeMonoid ha) (mk_one_one_mem_unitary_spinGaugeMonoid hb)).1 v
  simpa [constGaugeFrameChange] using this

theorem constGaugeFrameChange_one : constGaugeFrameChange 1 = 1 := by
  obtain ⟨-, h2, -⟩ := (Fact.out : FrameChangeActionProperties)
  ext1 v; exact h2 v

theorem norm_constGaugeFrameChange_apply {a : GaugeAmbientAlgebra 2 2} (ha : a ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : FieldSpace) : ‖constGaugeFrameChange a v‖ = ‖v‖ := by
  obtain ⟨h1, -⟩ := (Fact.out : FrameChangeActionProperties)
  exact (h1 _ _ (mk_one_one_mem_unitary_spinGaugeMonoid ha) (mk_one_one_mem_unitary_spinGaugeMonoid ha)).2.2.2.1 v

theorem opNorm_constGaugeFrameChange_le_one {a : GaugeAmbientAlgebra 2 2} (ha : a ∈ unitary (GaugeAmbientAlgebra 2 2)) : ‖constGaugeFrameChange a‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [norm_constGaugeFrameChange_apply ha]; simp

theorem fderiv_constGaugeFrameChange_comp {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge puncturedPlane g) {z : ℂ} (hz : z ∈ puncturedPlane) (w : ℂ) :
    fderiv ℝ (fun x => constGaugeFrameChange (g x)) z w = (fderiv ℝ constGaugeFrameChange 1 (fderiv ℝ g z w * star (g z))).comp (constGaugeFrameChange (g z)) := by
  have hU : ∀ x ∈ puncturedPlane, g x ∈ unitary (GaugeAmbientAlgebra 2 2) := hg.mem_unitary
  have hev : (fun x => constGaugeFrameChange (g x)) =ᶠ[𝓝 z]
      fun x => (ContinuousLinearMap.compL ℝ FieldSpace FieldSpace FieldSpace).flip (constGaugeFrameChange (g z)) (constGaugeFrameChange (g x * star (g z))) := by
    filter_upwards [isOpen_puncturedPlane.mem_nhds hz] with x hx
    ext1 v
    show constGaugeFrameChange (g x) v = constGaugeFrameChange (g x * star (g z)) (constGaugeFrameChange (g z) v)
    rw [← constGaugeFrameChange_mul (mul_mem (hU x hx) (Unitary.star_mem (hU z hz))) (hU z hz), mul_assoc,
      Unitary.star_mul_self_of_mem (hU z hz), mul_one]
  have hgd : DifferentiableAt ℝ g z :=
    (hg.contDiffOn.differentiableOn (by simp)).differentiableAt (isOpen_puncturedPlane.mem_nhds hz)
  rw [fderiv_comp_of_eventuallyEq_mul_right (contDiff_constGaugeFrameChange.differentiable (by simp)) _ _ hgd hev w, Unitary.mul_star_self_of_mem (hU z hz)]
  rfl
end

end FieldGaugeAction
end MonopoleEquations
