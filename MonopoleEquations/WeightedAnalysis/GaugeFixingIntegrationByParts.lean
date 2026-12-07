import MonopoleEquations.WeightedAnalysis.ConcreteRealization
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.CouplingWeightedInner
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

def invCoupling (t : GaugeFactor 2 2 → ℝ) : GaugeFactor 2 2 → ℝ := fun f => (t f)⁻¹

theorem couplingWeightedInner_eq_inner_couplingScale (t : GaugeFactor 2 2 → ℝ) (ξ η : GaugeAlgebra) : couplingWeightedInner t ξ η = ⟪ξ, InfinitesimalGaugeAlgebra.couplingScale (invCoupling t) η⟫ := by
  unfold couplingWeightedInner
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp [InfinitesimalGaugeAlgebra.couplingScale_apply, invCoupling]
  ring

theorem couplingWeightedInner_bracket_left (t : GaugeFactor 2 2 → ℝ) (a b c : GaugeAlgebra) : couplingWeightedInner t (InfinitesimalGaugeAlgebra.bracket a b) c = -couplingWeightedInner t b (InfinitesimalGaugeAlgebra.bracket a c) := by
  rw [couplingWeightedInner_eq_inner_couplingScale, couplingWeightedInner_eq_inner_couplingScale, InfinitesimalGaugeAlgebra.inner_bracket_eq_neg_inner_bracket, InfinitesimalGaugeAlgebra.couplingScale_bracket]

theorem couplingWeightedInner_couplingScale_left (t : GaugeFactor 2 2 → ℝ) (ht : ∀ f, t f ≠ 0) (x ξ : GaugeAlgebra) :
    couplingWeightedInner t (InfinitesimalGaugeAlgebra.couplingScale t x) ξ = ⟪x, ξ⟫ := by
  rw [couplingWeightedInner_eq_inner_couplingScale, InfinitesimalGaugeAlgebra.inner_couplingScale, InfinitesimalGaugeAlgebra.couplingScale_couplingScale]
  congr 1
  ext α
  simp [InfinitesimalGaugeAlgebra.couplingScale_apply, invCoupling, ht]

theorem inner_infinitesimalActionDual (Φ φ : MatterSpace) (ξ : GaugeAlgebra) : ⟪bifundamentalDoubletFirstRep.infinitesimalActionDual Φ φ, ξ⟫ = ⟪φ, infinitesimalRepresentation ξ Φ⟫ := by
  conv_rhs => rw [InfinitesimalGaugeAlgebra.eq_sum_smul_basisVector ξ]
  rw [map_sum, ContinuousLinearMap.sum_apply, inner_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, ContinuousLinearMap.smul_apply, inner_smul_right, real_inner_comm]
  simp only [QuaternionicRepresentation.infinitesimalActionDual]
  simp
  rw [mul_comm]
  congr 1
  exact real_inner_comm _ _

theorem couplingWeightedInner_add_left (t : GaugeFactor 2 2 → ℝ) (a b c : GaugeAlgebra) : couplingWeightedInner t (a + b) c = couplingWeightedInner t a c + couplingWeightedInner t b c := by
  simp only [couplingWeightedInner_eq_inner_couplingScale, inner_add_left]
theorem couplingWeightedInner_sub_left (t : GaugeFactor 2 2 → ℝ) (a b c : GaugeAlgebra) : couplingWeightedInner t (a - b) c = couplingWeightedInner t a c - couplingWeightedInner t b c := by
  simp only [couplingWeightedInner_eq_inner_couplingScale, inner_sub_left]
theorem couplingWeightedInner_neg_left (t : GaugeFactor 2 2 → ℝ) (a c : GaugeAlgebra) : couplingWeightedInner t (-a) c = -couplingWeightedInner t a c := by
  simp only [couplingWeightedInner_eq_inner_couplingScale, inner_neg_left]
theorem couplingWeightedInner_smul_left (t : GaugeFactor 2 2 → ℝ) (r : ℝ) (a c : GaugeAlgebra) : couplingWeightedInner t (r • a) c = r * couplingWeightedInner t a c := by
  simp only [couplingWeightedInner_eq_inner_couplingScale, real_inner_smul_left]
theorem couplingWeightedInner_add_right (t : GaugeFactor 2 2 → ℝ) (a b c : GaugeAlgebra) : couplingWeightedInner t c (a + b) = couplingWeightedInner t c a + couplingWeightedInner t c b := by
  simp only [couplingWeightedInner_eq_inner_couplingScale, map_add, inner_add_right]
theorem couplingWeightedInner_neg_right (t : GaugeFactor 2 2 → ℝ) (a c : GaugeAlgebra) : couplingWeightedInner t c (-a) = -couplingWeightedInner t c a := by
  simp only [couplingWeightedInner_eq_inner_couplingScale, map_neg, inner_neg_right]
theorem couplingWeightedInner_smul_right (t : GaugeFactor 2 2 → ℝ) (r : ℝ) (a c : GaugeAlgebra) : couplingWeightedInner t c (r • a) = r * couplingWeightedInner t c a := by
  simp only [couplingWeightedInner_eq_inner_couplingScale, map_smul, real_inner_smul_right]

theorem fderiv_mul_couplingWeightedInner (t : GaugeFactor 2 2 → ℝ) {f : ℂ → ℝ} {g h : ℂ → GaugeAlgebra} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) (w : ℂ) :
    fderiv ℝ (fun x => f x * couplingWeightedInner t (g x) (h x)) z w = fderiv ℝ f z w * couplingWeightedInner t (g z) (h z) +
      f z * (couplingWeightedInner t (fderiv ℝ g z w) (h z) + couplingWeightedInner t (g z) (fderiv ℝ h z w)) := by
  have e : (fun x => f x * couplingWeightedInner t (g x) (h x)) = fun x => f x * ⟪g x, InfinitesimalGaugeAlgebra.couplingScale (invCoupling t) (h x)⟫ := by
    funext x; rw [couplingWeightedInner_eq_inner_couplingScale]
  have hh' : HasFDerivAt (fun x => InfinitesimalGaugeAlgebra.couplingScale (invCoupling t) (h x)) ((InfinitesimalGaugeAlgebra.couplingScale (invCoupling t)).comp (fderiv ℝ h z)) z :=
    (InfinitesimalGaugeAlgebra.couplingScale (invCoupling t)).hasFDerivAt.comp z hh.hasFDerivAt
  have hi := hg.hasFDerivAt.inner ℝ hh'
  have hp : HasFDerivAt (fun x => f x * ⟪g x, InfinitesimalGaugeAlgebra.couplingScale (invCoupling t) (h x)⟫) _ z := hf.hasFDerivAt.mul hi
  rw [e, hp.fderiv]
  simp [couplingWeightedInner_eq_inner_couplingScale, fderivInnerCLM_apply]
  ring

theorem differentiableAt_fst_apply {v : ℂ → FieldSpace} {z : ℂ} (hv : DifferentiableAt ℝ v z) (i : Fin 4) :
    DifferentiableAt ℝ (fun x => (v x).fst i) z :=
  ((PiLp.proj 2 (fun _ : Fin 4 => GaugeAlgebra) i).comp (WithLp.fstL 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace)).differentiableAt.comp z hv

theorem differentiableAt_potentialRe {m : WarpedMetric} {v : ℂ → FieldSpace} {z : ℂ} (hσ : DifferentiableAt ℝ m.logConformalFactor z) (hv : DifferentiableAt ℝ v z) :
    DifferentiableAt ℝ (potentialRe m v) z := (Real.differentiableAt_exp.comp z hσ).smul (differentiableAt_fst_apply hv 0)
theorem differentiableAt_potentialIm {m : WarpedMetric} {v : ℂ → FieldSpace} {z : ℂ} (hσ : DifferentiableAt ℝ m.logConformalFactor z) (hv : DifferentiableAt ℝ v z) :
    DifferentiableAt ℝ (potentialIm m v) z := (Real.differentiableAt_exp.comp z hσ).smul (differentiableAt_fst_apply hv 2)

end MonopoleEquations.CouplingWeightedInner

namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex CouplingWeightedInner

theorem gaugeFixingIntegrationByParts [Fact LinearizationCoordFormulas] [Fact InterpolatedMetricFamilyProperties] [Fact WeightProperties] : GaugeFixingIntegrationByParts := by
  intro D hD s c v ξ hc hv hξ z hz
  have hO : IsOpen originComplement := isOpen_compl_singleton
  have hτ : D.path.tauAt s ∈ Set.Icc (0:ℝ) 1 := (((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.2.2.1 s).1
  have ht : ∀ f, D.couplings f ≠ 0 := fun f => ((((Fact.out : WeightProperties).2.2.2.2.2.2 D hD).2.2.2.2.1 f).1).ne'
  have hsm : (D.warpedMetricAt s).IsSmoothPositiveOn originComplement := ((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 (D.path.tauAt s) hτ).1
  have dA : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}, ContDiffOn ℝ ∞ f originComplement →
      DifferentiableAt ℝ f z := fun hf => (hf.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hz)
  have hcz := dA hc
  have hvz := dA hv
  have hξz := dA hξ
  have hσ := dA hsm.contDiffOn_logConformalFactor
  have hP := dA hsm.contDiffOn_firstFiberWarp
  have hQ := dA hsm.contDiffOn_secondFiberWarp
  obtain ⟨hPp, hQp⟩ := hsm.fiberWarps_pos z hz
  obtain ⟨-, -, h3, -, -, -, -, h8⟩ := (Fact.out : LinearizationCoordFormulas) (D.warpedMetricAt s) originComplement hsm D.couplings c v z hz hcz hvz
  rw [h8 ξ hξz]
  have hg : gaugeFixingCondition D.couplings (D.warpedMetricAt s) c v z = (deformationFirstOrderPart (D.warpedMetricAt s) c v z).fst.fst -
      (2:ℝ) • InfinitesimalGaugeAlgebra.couplingScale D.couplings (bifundamentalDoubletFirstRep.infinitesimalActionDual (c z).snd (v z).snd) := rfl
  rw [hg]
  have hAt := CouplingWeightedInner.differentiableAt_potentialRe hσ hvz
  have hAh := CouplingWeightedInner.differentiableAt_potentialIm hσ hvz
  have hW : DifferentiableAt ℝ (D.warpedMetricAt s).fiberWarpProduct z := hP.mul hQ
  simp only [derivAlongReal, derivAlongImag]
  rw [fderiv_mul_couplingWeightedInner D.couplings hW hAt hξz, fderiv_mul_couplingWeightedInner D.couplings hW hAh hξz]
  have hWd : ∀ w, fderiv ℝ (D.warpedMetricAt s).fiberWarpProduct z w = fderiv ℝ (D.warpedMetricAt s).firstFiberWarp z w * (D.warpedMetricAt s).secondFiberWarp z + (D.warpedMetricAt s).firstFiberWarp z * fderiv ℝ (D.warpedMetricAt s).secondFiberWarp z w := by
    intro w
    have : HasFDerivAt (fun x => (D.warpedMetricAt s).firstFiberWarp x * (D.warpedMetricAt s).secondFiberWarp x) _ z := hP.hasFDerivAt.mul hQ.hasFDerivAt
    rw [show (D.warpedMetricAt s).fiberWarpProduct = fun x => (D.warpedMetricAt s).firstFiberWarp x * (D.warpedMetricAt s).secondFiberWarp x from rfl, this.fderiv]
    simp; ring
  have hlP : ∀ w, fderiv ℝ (D.warpedMetricAt s).firstFiberWarp z w = (D.warpedMetricAt s).firstFiberWarp z * fderiv ℝ (logFirstFiberWarp (D.warpedMetricAt s)) z w := by
    intro w
    rw [show logFirstFiberWarp (D.warpedMetricAt s) = fun x => Real.log ((D.warpedMetricAt s).firstFiberWarp x) from rfl, (hP.hasFDerivAt.log hPp.ne').fderiv]
    simp [hPp.ne']
  have hlQ : ∀ w, fderiv ℝ (D.warpedMetricAt s).secondFiberWarp z w = (D.warpedMetricAt s).secondFiberWarp z * fderiv ℝ (logSecondFiberWarp (D.warpedMetricAt s)) z w := by
    intro w
    rw [show logSecondFiberWarp (D.warpedMetricAt s) = fun x => Real.log ((D.warpedMetricAt s).secondFiberWarp x) from rfl, (hQ.hasFDerivAt.log hQp.ne').fderiv]
    simp [hQp.ne']
  rw [hWd, hWd, hlP, hlP, hlQ, hlQ]
  have h3' := congrArg (fun y => couplingWeightedInner D.couplings y (ξ z)) h3
  simp only [adjointCovDerivRe, adjointCovDerivIm, derivAlongReal, derivAlongImag, couplingWeightedInner_smul_left, couplingWeightedInner_add_left, couplingWeightedInner_neg_left, couplingWeightedInner_sub_left, couplingWeightedInner_bracket_left] at h3'
  have hM : couplingWeightedInner D.couplings (InfinitesimalGaugeAlgebra.couplingScale D.couplings (bifundamentalDoubletFirstRep.infinitesimalActionDual (c z).snd (v z).snd)) (ξ z) = ⟪(v z).snd, infinitesimalRepresentation (ξ z) (c z).snd⟫ := by
    rw [couplingWeightedInner_couplingScale_left _ ht, inner_infinitesimalActionDual]
  simp only [Fin.sum_univ_four, adjointCovDerivRe, adjointCovDerivIm, derivAlongReal, derivAlongImag, couplingWeightedInner_smul_left, couplingWeightedInner_sub_left, hM, firstFiberPotential, secondFiberPotential, spinorField, WarpedMetric.volumeDensity, WarpedMetric.fiberWarpProduct, potentialRe, potentialIm] at h3' ⊢
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, couplingWeightedInner_smul_right, couplingWeightedInner_add_right, couplingWeightedInner_neg_right]
  rw [show Real.exp (2 * (D.warpedMetricAt s).logConformalFactor z) = Real.exp ((D.warpedMetricAt s).logConformalFactor z) * Real.exp ((D.warpedMetricAt s).logConformalFactor z) by
    rw [two_mul, Real.exp_add]] at h3' ⊢
  rw [Real.exp_neg]
  have hE : Real.exp ((D.warpedMetricAt s).logConformalFactor z) * (Real.exp ((D.warpedMetricAt s).logConformalFactor z))⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
  set E := Real.exp ((D.warpedMetricAt s).logConformalFactor z)
  set vz₀ := (WithLp.fst (v z)).ofLp 0
  set vz₂ := (WithLp.fst (v z)).ofLp 2
  set c0 := (WithLp.fst (c z)).ofLp 0
  set c2 := (WithLp.fst (c z)).ofLp 2
  linear_combination ((D.warpedMetricAt s).firstFiberWarp z * (D.warpedMetricAt s).secondFiberWarp z) * h3' - ((D.warpedMetricAt s).firstFiberWarp z * (D.warpedMetricAt s).secondFiberWarp z * E *
    (couplingWeightedInner D.couplings vz₀ ((fderiv ℝ ξ z) 1) + couplingWeightedInner D.couplings vz₀ ((InfinitesimalGaugeAlgebra.bracket (E • c0)) (ξ z)) +
      couplingWeightedInner D.couplings vz₂ ((fderiv ℝ ξ z) Complex.I) + couplingWeightedInner D.couplings vz₂ ((InfinitesimalGaugeAlgebra.bracket (E • c2)) (ξ z)))) * hE

instance instFactGaugeFixingAdjoint [Fact LinearizationCoordFormulas] [Fact InterpolatedMetricFamilyProperties] [Fact WeightProperties] : Fact GaugeFixingIntegrationByParts :=
  ⟨gaugeFixingIntegrationByParts⟩
end MonopoleEquations
