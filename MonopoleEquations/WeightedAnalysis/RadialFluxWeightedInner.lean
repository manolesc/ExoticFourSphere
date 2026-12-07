import MonopoleEquations.WeightedAnalysis.CircleFluxEstimates
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace RadialFluxEstimates
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

@[simp] theorem mkField_fst (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) (i : Fin 4) : (mkField a φ).fst i = a i := rfl
@[simp] theorem mkField_snd (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) : (mkField a φ).snd = φ := rfl

def invCouplingInnerBilinear (t : GaugeFactor 2 2 → ℝ) : GaugeAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ GaugeAlgebra GaugeAlgebra ℝ).flip (InfinitesimalGaugeAlgebra.couplingScale (fun f => (t f)⁻¹))).comp (innerSL ℝ)

theorem invCouplingInnerBilinear_apply (t : GaugeFactor 2 2 → ℝ) (ξ η : GaugeAlgebra) : invCouplingInnerBilinear t ξ η = couplingWeightedInner t ξ η := by
  simp only [invCouplingInnerBilinear, couplingWeightedInner, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, innerSL_apply_apply,
    PiLp.inner_apply, InfinitesimalGaugeAlgebra.couplingScale_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp [div_eq_mul_inv]; ring

theorem couplingWeightedInner_comm (t : GaugeFactor 2 2 → ℝ) (ξ η : GaugeAlgebra) : couplingWeightedInner t ξ η = couplingWeightedInner t η ξ := by
  simp only [couplingWeightedInner]; refine Finset.sum_congr rfl fun α _ => ?_; ring

theorem couplingWeightedInner_smul_left (t : GaugeFactor 2 2 → ℝ) (a : ℝ) (ξ η : GaugeAlgebra) : couplingWeightedInner t (a • ξ) η = a * couplingWeightedInner t ξ η := by
  simp only [← invCouplingInnerBilinear_apply, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem couplingWeightedInner_smul_right (t : GaugeFactor 2 2 → ℝ) (a : ℝ) (ξ η : GaugeAlgebra) : couplingWeightedInner t ξ (a • η) = a * couplingWeightedInner t ξ η := by
  simp only [← invCouplingInnerBilinear_apply, map_smul, smul_eq_mul]

theorem couplingWeightedInner_bracket_left (t : GaugeFactor 2 2 → ℝ) (a ξ η : GaugeAlgebra) : couplingWeightedInner t (InfinitesimalGaugeAlgebra.bracket a ξ) η = -couplingWeightedInner t ξ (InfinitesimalGaugeAlgebra.bracket a η) := by
  simp only [← invCouplingInnerBilinear_apply, invCouplingInnerBilinear, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, innerSL_apply_apply]
  rw [InfinitesimalGaugeAlgebra.inner_bracket_eq_neg_inner_bracket, InfinitesimalGaugeAlgebra.couplingScale_bracket]

theorem couplingWeightedInner_add_left (t : GaugeFactor 2 2 → ℝ) (ξ ξ' η : GaugeAlgebra) : couplingWeightedInner t (ξ + ξ') η = couplingWeightedInner t ξ η + couplingWeightedInner t ξ' η := by
  simp only [← invCouplingInnerBilinear_apply, map_add, ContinuousLinearMap.add_apply]

theorem couplingWeightedInner_add_right (t : GaugeFactor 2 2 → ℝ) (ξ η η' : GaugeAlgebra) : couplingWeightedInner t ξ (η + η') = couplingWeightedInner t ξ η + couplingWeightedInner t ξ η' := by
  simp only [← invCouplingInnerBilinear_apply, map_add]

theorem couplingWeightedInner_neg_right (t : GaugeFactor 2 2 → ℝ) (ξ η : GaugeAlgebra) : couplingWeightedInner t ξ (-η) = -couplingWeightedInner t ξ η := by
  simp only [← invCouplingInnerBilinear_apply, map_neg]

theorem couplingWeightedInner_neg_left (t : GaugeFactor 2 2 → ℝ) (ξ η : GaugeAlgebra) : couplingWeightedInner t (-ξ) η = -couplingWeightedInner t ξ η := by
  simp only [← invCouplingInnerBilinear_apply, map_neg, ContinuousLinearMap.neg_apply]

theorem couplingWeightedInner_zero_left (t : GaugeFactor 2 2 → ℝ) (η : GaugeAlgebra) : couplingWeightedInner t 0 η = 0 := by simp [couplingWeightedInner]

theorem couplingWeightedInner_bracket_self (t : GaugeFactor 2 2 → ℝ) (a ξ : GaugeAlgebra) : couplingWeightedInner t (InfinitesimalGaugeAlgebra.bracket a ξ) ξ = 0 := by
  have h := couplingWeightedInner_bracket_left t a ξ ξ
  rw [couplingWeightedInner_comm t ξ] at h
  linarith

theorem couplingWeightedInner_self_nonneg {t : GaugeFactor 2 2 → ℝ} (ht : ∀ f, 0 < t f) (ξ : GaugeAlgebra) : 0 ≤ couplingWeightedInner t ξ ξ :=
  Finset.sum_nonneg fun α _ => div_nonneg (mul_self_nonneg _) (ht _).le

theorem eq_zero_of_couplingWeightedInner_self_eq_zero {t : GaugeFactor 2 2 → ℝ} (ht : ∀ f, 0 < t f) {ξ : GaugeAlgebra} (h : couplingWeightedInner t ξ ξ = 0) : ξ = 0 := by
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun α _ => div_nonneg (mul_self_nonneg (ξ α)) (ht α.factor).le)).1 h
  ext α
  have h1 := h2 α (Finset.mem_univ _)
  rcases div_eq_zero_iff.1 h1 with h1 | h1
  · simpa using mul_self_eq_zero.1 h1
  · exact absurd h1 (ht _).ne'

theorem exists_abs_couplingWeightedInner_le (t : GaugeFactor 2 2 → ℝ) : ∃ K, 0 ≤ K ∧ ∀ ξ η, |couplingWeightedInner t ξ η| ≤ K * (‖ξ‖ * ‖η‖) :=
  ⟨‖invCouplingInnerBilinear t‖, norm_nonneg _, fun ξ η => by
    rw [← invCouplingInnerBilinear_apply, ← Real.norm_eq_abs, ← mul_assoc]; exact (invCouplingInnerBilinear t).le_opNorm₂ ξ η⟩

theorem couplingWeightedInner_eq_inner_couplingScale (t : GaugeFactor 2 2 → ℝ) (ξ η : GaugeAlgebra) : couplingWeightedInner t ξ η = ⟪InfinitesimalGaugeAlgebra.couplingScale (fun f => (t f)⁻¹) ξ, η⟫ := by
  simp only [couplingWeightedInner, PiLp.inner_apply, InfinitesimalGaugeAlgebra.couplingScale_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun α _ => by ring

theorem imaginaryUnitGauge_mem_unitary : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [mem_unitary_iff]
  refine ⟨fun a => ?_, fun b => ?_⟩
  · fin_cases a <;> simp [imaginaryUnitGauge, norm_imaginaryUnits]
  · simp [imaginaryUnitGauge]

theorem couplingWeightedInner_adjointAction (t : GaugeFactor 2 2 → ℝ) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) (ξ η : GaugeAlgebra) :
    couplingWeightedInner t (InfinitesimalGaugeAlgebra.adjointAction h ξ) (InfinitesimalGaugeAlgebra.adjointAction h η) = couplingWeightedInner t ξ η := by
  rw [couplingWeightedInner_eq_inner_couplingScale, couplingWeightedInner_eq_inner_couplingScale, InfinitesimalGaugeAlgebra.couplingScale_adjointAction, InfinitesimalGaugeAlgebra.inner_adjointAction_adjointAction_of_mem_unitary hh]

theorem couplingWeightedInner_gaugeNegationSymmetry (t : GaugeFactor 2 2 → ℝ) (ξ η : GaugeAlgebra) : couplingWeightedInner t (gaugeNegationSymmetry ξ) (gaugeNegationSymmetry η) = couplingWeightedInner t ξ η := couplingWeightedInner_adjointAction t imaginaryUnitGauge_mem_unitary ξ η

theorem gaugeNegationSymmetry_bracket (ξ η : GaugeAlgebra) : gaugeNegationSymmetry (InfinitesimalGaugeAlgebra.bracket ξ η) = InfinitesimalGaugeAlgebra.bracket (gaugeNegationSymmetry ξ) (gaugeNegationSymmetry η) := InfinitesimalGaugeAlgebra.adjointAction_bracket_of_mem_unitary imaginaryUnitGauge_mem_unitary ξ η

theorem inner_bracket_self (a ξ : GaugeAlgebra) : ⟪InfinitesimalGaugeAlgebra.bracket a ξ, ξ⟫ = 0 := by
  have h := InfinitesimalGaugeAlgebra.inner_bracket_eq_neg_inner_bracket a ξ ξ
  rw [real_inner_comm (InfinitesimalGaugeAlgebra.bracket a ξ) ξ] at h
  linarith

section
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem differentiableAt_of_contDiffOn_of_isOpen {U : Set ℂ} {z : ℂ} {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) (ho : IsOpen U) (hz : z ∈ U) :
    DifferentiableAt ℝ f z :=
  (hf.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)

theorem contDiffOn_fderiv_of_isOpen {U : Set ℂ} {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) (ho : IsOpen U) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z) U :=
  hf.fderiv_of_isOpen ho (by exact le_of_eq rfl |>.trans' (by simp))

theorem contDiffOn_fderiv_apply {U : Set ℂ} {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) (ho : IsOpen U) (v : ℂ) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z v) U :=
  (contDiffOn_fderiv_of_isOpen hf ho).clm_apply contDiffOn_const

theorem contDiffOn_fderiv_apply_self {U : Set ℂ} {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) (ho : IsOpen U) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z z) U :=
  (contDiffOn_fderiv_of_isOpen hf ho).clm_apply contDiffOn_id

theorem fderiv_smul_apply {g : ℂ → ℝ} {f : ℂ → A} {z : ℂ} (hg : DifferentiableAt ℝ g z) (hf : DifferentiableAt ℝ f z)
    (v : ℂ) : fderiv ℝ (fun y => g y • f y) z v = g z • fderiv ℝ f z v + fderiv ℝ g z v • f z := by
  rw [show fderiv ℝ (fun y => g y • f y) z = _ from (hg.hasFDerivAt.smul hf.hasFDerivAt).fderiv]; simp

theorem fderiv_bilinear_apply (L : A →L[ℝ] A →L[ℝ] B) {f g : ℂ → A} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (v : ℂ) :
    fderiv ℝ (fun y => L (f y) (g y)) z v = L (fderiv ℝ f z v) (g z) + L (f z) (fderiv ℝ g z v) := by
  rw [L.fderiv_of_bilinear hf hg]; simp [add_comm]

end

theorem contDiffOn_mkField {U : Set ℂ} (a : Fin 4 → ℂ → GaugeAlgebra) (φ : ℂ → MatterSpace) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hφ : ContDiffOn ℝ ∞ φ U) : ContDiffOn ℝ ∞ (fun z => mkField (fun i => a i z) (φ z)) U := by
  let L : ((Fin 4 → GaugeAlgebra) × MatterSpace) →L[ℝ] FieldSpace :=
    mkFieldCLM (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin 4 → GaugeAlgebra) MatterSpace))
      (ContinuousLinearMap.snd ℝ _ _)
  have h : (fun z => mkField (fun i => a i z) (φ z)) = fun z => L ((fun i => a i z), φ z) := by
    funext z; rfl
  rw [h]
  exact L.contDiff.comp_contDiffOn ((contDiffOn_pi.2 ha).prodMk hφ)

theorem contDiffOn_bracket {U : Set ℂ} {f g : ℂ → GaugeAlgebra} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun z => InfinitesimalGaugeAlgebra.bracket (f z) (g z)) U :=
  (InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn hf).clm_apply hg

theorem contDiffOn_couplingWeightedInner (t : GaugeFactor 2 2 → ℝ) {U : Set ℂ} {f g : ℂ → GaugeAlgebra} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) : ContDiffOn ℝ ∞ (fun z => couplingWeightedInner t (f z) (g z)) U := by
  have : (fun z => couplingWeightedInner t (f z) (g z)) = fun z => invCouplingInnerBilinear t (f z) (g z) :=
    funext fun z => (invCouplingInnerBilinear_apply t _ _).symm
  rw [this]; exact ((invCouplingInnerBilinear t).contDiff.comp_contDiffOn hf).clm_apply hg

theorem contDiffOn_fst_apply {U : Set ℂ} {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) (j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => (c z).fst j) U :=
  ((connectionComponent j).contDiff.comp_contDiffOn hc)

theorem contDiffOn_fieldSnd_comp {U : Set ℂ} {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U) :
    ContDiffOn ℝ ∞ (fun z => (c z).snd) U :=
  (spinorComponent.contDiff.comp_contDiffOn hc)

end RadialFluxEstimates
end MonopoleEquations
