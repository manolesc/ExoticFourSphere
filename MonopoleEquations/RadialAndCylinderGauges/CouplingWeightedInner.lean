import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace SpinorCurrentSumOfSquares
open PlanarFieldEquations

theorem complexCoord_complexEmbedding (z : ℂ) : planeComplexCoord (complexEmbedding z) = z := by
  apply Complex.ext <;> simp [planeComplexCoord, complexEmbedding]

section
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem differentiableAt_of_contDiffOn_of_isOpen {U : Set ℂ} {z : ℂ} {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) (ho : IsOpen U) (hz : z ∈ U) :
    DifferentiableAt ℝ f z :=
  (hf.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)

theorem contDiffOn_fderiv_apply {U : Set ℂ} {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) (ho : IsOpen U) (v : ℂ) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z v) U :=
  (hf.fderiv_of_isOpen ho (by exact le_of_eq rfl |>.trans' (by simp))).clm_apply contDiffOn_const

theorem fderiv_add_apply {f g : ℂ → A} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (v : ℂ) :
    fderiv ℝ (fun y => f y + g y) z v = fderiv ℝ f z v + fderiv ℝ g z v := by
  show fderiv ℝ (f + g) z v = _
  rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]; rfl

theorem fderiv_smul_apply {g : ℂ → ℝ} {f : ℂ → A} {z : ℂ} (hg : DifferentiableAt ℝ g z) (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ (fun y => g y • f y) z v = g z • fderiv ℝ f z v + fderiv ℝ g z v • f z := by
  rw [show fderiv ℝ (fun y => g y • f y) z = _ from (hg.hasFDerivAt.smul hf.hasFDerivAt).fderiv]; simp

theorem fderiv_const_mul_apply {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (a : ℝ) (v : ℂ) :
    fderiv ℝ (fun y => a * f y) z v = a * fderiv ℝ f z v := by
  rw [(hf.hasFDerivAt.const_mul a).fderiv]; simp

theorem fderiv_bilinear_apply (L : A →L[ℝ] A →L[ℝ] B) {f g : ℂ → A} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (v : ℂ) :
    fderiv ℝ (fun y => L (f y) (g y)) z v = L (fderiv ℝ f z v) (g z) + L (f z) (fderiv ℝ g z v) := by
  rw [L.fderiv_of_bilinear hf hg]; simp [add_comm]

theorem fderiv_log_apply {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (h0 : f z ≠ 0) (v : ℂ) :
    fderiv ℝ (fun y => Real.log (f y)) z v = fderiv ℝ f z v / f z := by
  rw [(hf.hasFDerivAt.log h0).fderiv]; simp [div_eq_inv_mul]

theorem fderiv_fderiv_apply_comm {U : Set ℂ} {z : ℂ} {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f U) (ho : IsOpen U) (hz : z ∈ U)
    (v w : ℂ) : fderiv ℝ (fun y => fderiv ℝ f y w) z v = fderiv ℝ (fun y => fderiv ℝ f y v) z w := by
  have hfa : ContDiffAt ℝ ∞ f z := hf.contDiffAt (ho.mem_nhds hz)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hfa.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
  rw [fderiv_clm_apply hd (differentiableAt_const w), fderiv_clm_apply hd (differentiableAt_const v)]
  simp
  exact hfa.isSymmSndFDerivAt (by simp; first | exact le_top | norm_cast) v w
end

def scaledInnerBilin (t : GaugeFactor 2 2 → ℝ) : GaugeAlgebra →L[ℝ] GaugeAlgebra →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ GaugeAlgebra GaugeAlgebra ℝ).flip (InfinitesimalGaugeAlgebra.couplingScale (fun f => (t f)⁻¹))).comp (innerSL ℝ)

theorem scaledInnerBilin_apply (t : GaugeFactor 2 2 → ℝ) (ξ η : GaugeAlgebra) : scaledInnerBilin t ξ η = couplingWeightedInner t ξ η := by
  simp only [scaledInnerBilin, couplingWeightedInner, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, innerSL_apply_apply,
    PiLp.inner_apply, InfinitesimalGaugeAlgebra.couplingScale_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp [div_eq_mul_inv]; ring

theorem couplingWeightedInner_comm (t : GaugeFactor 2 2 → ℝ) (ξ η : GaugeAlgebra) : couplingWeightedInner t ξ η = couplingWeightedInner t η ξ := by
  simp only [couplingWeightedInner]; refine Finset.sum_congr rfl fun α _ => ?_; ring

theorem couplingWeightedInner_smul_left (t : GaugeFactor 2 2 → ℝ) (a : ℝ) (ξ η : GaugeAlgebra) : couplingWeightedInner t (a • ξ) η = a * couplingWeightedInner t ξ η := by
  simp only [← scaledInnerBilin_apply, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem couplingWeightedInner_smul_right (t : GaugeFactor 2 2 → ℝ) (a : ℝ) (ξ η : GaugeAlgebra) : couplingWeightedInner t ξ (a • η) = a * couplingWeightedInner t ξ η := by
  simp only [← scaledInnerBilin_apply, map_smul, smul_eq_mul]

theorem couplingWeightedInner_bracket_left (t : GaugeFactor 2 2 → ℝ) (a ξ η : GaugeAlgebra) : couplingWeightedInner t (InfinitesimalGaugeAlgebra.bracket a ξ) η = -couplingWeightedInner t ξ (InfinitesimalGaugeAlgebra.bracket a η) := by
  simp only [← scaledInnerBilin_apply, scaledInnerBilin, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, innerSL_apply_apply]
  rw [InfinitesimalGaugeAlgebra.inner_bracket_eq_neg_inner_bracket, InfinitesimalGaugeAlgebra.couplingScale_bracket]

theorem couplingWeightedInner_add_left (t : GaugeFactor 2 2 → ℝ) (ξ ξ' η : GaugeAlgebra) : couplingWeightedInner t (ξ + ξ') η = couplingWeightedInner t ξ η + couplingWeightedInner t ξ' η := by
  simp only [← scaledInnerBilin_apply, map_add, ContinuousLinearMap.add_apply]

theorem couplingWeightedInner_add_right (t : GaugeFactor 2 2 → ℝ) (ξ η η' : GaugeAlgebra) : couplingWeightedInner t ξ (η + η') = couplingWeightedInner t ξ η + couplingWeightedInner t ξ η' := by
  simp only [← scaledInnerBilin_apply, map_add]

theorem couplingWeightedInner_neg_right (t : GaugeFactor 2 2 → ℝ) (ξ η : GaugeAlgebra) : couplingWeightedInner t ξ (-η) = -couplingWeightedInner t ξ η := by
  simp only [← scaledInnerBilin_apply, map_neg]

theorem couplingWeightedInner_bracket_cyclic (t : GaugeFactor 2 2 → ℝ) (F ξ η : GaugeAlgebra) : couplingWeightedInner t ξ (InfinitesimalGaugeAlgebra.bracket F η) = couplingWeightedInner t F (InfinitesimalGaugeAlgebra.bracket η ξ) := by
  have h1 : InfinitesimalGaugeAlgebra.bracket F ξ = -InfinitesimalGaugeAlgebra.bracket ξ F := by rw [InfinitesimalGaugeAlgebra.bracket_anticomm F ξ]
  have h2 : InfinitesimalGaugeAlgebra.bracket ξ η = -InfinitesimalGaugeAlgebra.bracket η ξ := by rw [InfinitesimalGaugeAlgebra.bracket_anticomm ξ η]
  calc couplingWeightedInner t ξ (InfinitesimalGaugeAlgebra.bracket F η) = couplingWeightedInner t (InfinitesimalGaugeAlgebra.bracket F η) ξ := couplingWeightedInner_comm _ _ _
    _ = -couplingWeightedInner t η (InfinitesimalGaugeAlgebra.bracket F ξ) := couplingWeightedInner_bracket_left _ _ _ _
    _ = couplingWeightedInner t η (InfinitesimalGaugeAlgebra.bracket ξ F) := by rw [h1, couplingWeightedInner_neg_right, neg_neg]
    _ = couplingWeightedInner t (InfinitesimalGaugeAlgebra.bracket ξ F) η := couplingWeightedInner_comm _ _ _
    _ = -couplingWeightedInner t F (InfinitesimalGaugeAlgebra.bracket ξ η) := couplingWeightedInner_bracket_left _ _ _ _
    _ = couplingWeightedInner t F (InfinitesimalGaugeAlgebra.bracket η ξ) := by rw [h2, couplingWeightedInner_neg_right, neg_neg]

theorem sq_mul_couplingWeightedInner_sub_eq_four_mul (t : GaugeFactor 2 2 → ℝ) {s : ℝ} (hs : s ≠ 0) {p q u v : GaugeAlgebra} (hp : s • p = u + v)
    (hq : s • q = u - v) : s ^ 2 * (couplingWeightedInner t p p - couplingWeightedInner t q q) = 4 * couplingWeightedInner t u v := by
  have hp' : p = s⁻¹ • (u + v) := by rw [← hp, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hq' : q = s⁻¹ • (u - v) := by rw [← hq, smul_smul, inv_mul_cancel₀ hs, one_smul]
  rw [hp', hq']
  simp only [couplingWeightedInner, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  field_simp; ring

theorem couplingWeightedNormSq_eq_sum (t : GaugeFactor 2 2 → ℝ) (η : SelfDualTensor GaugeAlgebra) : couplingWeightedNormSq t η = ∑ a, couplingWeightedInner t (η a) (η a) := by
  simp only [couplingWeightedNormSq, couplingWeightedInner]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
  ring

theorem couplingWeightedNormSq_sub_scaledMomentMap (t : GaugeFactor 2 2 → ℝ) (ht : ∀ f, t f ≠ 0) (F : SelfDualTensor GaugeAlgebra) (v : MatterSpace) :
    couplingWeightedNormSq t (F - bifundamentalDoubletFirstRep.scaledMomentMap t v v) = couplingWeightedNormSq t F - 2 * ∑ a, ⟪F a, bifundamentalDoubletFirstRep.polarizedMomentMap a v v⟫ + bifundamentalDoubletFirstRep.weightedMomentMapNormSq t v := by
  simp only [couplingWeightedNormSq, QuaternionicRepresentation.weightedMomentMapNormSq, QuaternionicRepresentation.momentMap, QuaternionicRepresentation.scaledMomentMap, PiLp.sub_apply, PiLp.inner_apply,
    InfinitesimalGaugeAlgebra.couplingScale_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
  have := ht α.factor
  simp only [RCLike.inner_apply, conj_trivial]
  field_simp; ring

theorem doubletCouplings_ne_zero {t₀ t' : ℝ} (h₀ : 0 < t₀) (h' : 0 < t') (f : GaugeFactor 2 2) : doubletCouplings t₀ t' f ≠ 0 := by
  rcases f with i | i <;> fin_cases i <;> simp [doubletCouplings] <;> linarith
end SpinorCurrentSumOfSquares
end MonopoleEquations
