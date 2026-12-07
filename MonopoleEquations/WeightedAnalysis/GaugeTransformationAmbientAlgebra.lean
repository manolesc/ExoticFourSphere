import MonopoleEquations.WeightedAnalysis.GenericPerturbations
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraContinuousLinear
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentations
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace GaugeTransformationDecay
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := isQuaternionicUnitary_bifundamentalDoubletFirstRep
def toAmbientAlgebraCLM : ModelFibreAlgebra →L[ℝ] GaugeAmbientAlgebra 2 2 := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.1.choose
theorem toAmbientAlgebraCLM_apply (w : ModelFibreAlgebra) : toAmbientAlgebraCLM w = w.gaugePart := (fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.1.choose_spec w
theorem gaugePart_mk (g : GaugeAmbientAlgebra 2 2) a p m : (FibreAlgebra.mk g a p m : ModelFibreAlgebra).gaugePart = g :=
  ((fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g a p m).1
theorem gaugePart_mul (a b : ModelFibreAlgebra) : (a.mul b).gaugePart = a.gaugePart * b.gaugePart := gaugePart_mk _ _ _ _
theorem gaugePart_fibreOne : (fibreOne : ModelFibreAlgebra).gaugePart = 1 := gaugePart_mk _ _ _ _
theorem gaugePart_infinitesimalToFibreAlgebra (ξ : GaugeAlgebra) : (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra ξ : ModelFibreAlgebra).gaugePart = InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ := gaugePart_mk _ _ _ _

theorem imaginaryUnitGauge_mem_unitary : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [mem_unitary_iff]
  refine ⟨fun a => ?_, fun b => ?_⟩
  · fin_cases a <;> simp [imaginaryUnitGauge, norm_imaginaryUnits]
  · simp [imaginaryUnitGauge]

theorem ne_zero_of_mem_puncturedPlane {z : ℂ} (hz : z ∈ originComplement) : z ≠ 0 := hz

theorem sq_scaled_norm_iteratedFDeriv_le_scaledJetNormSq {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (j : ℕ) (z : ℂ) :
    (lengthScale z ^ j * ‖iteratedFDeriv ℝ j f z‖) ^ 2 ≤ scaledJetNormSq j f z := by
  unfold scaledJetNormSq
  exact Finset.single_le_sum (f := fun i => (lengthScale z ^ i * ‖iteratedFDeriv ℝ i f z‖) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.self_mem_range_succ j)

theorem scaledDerivBoundNearOrigin_of_scaledJetNormSq_le [Fact ScaleFunctionsProperties] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A)
    (a : ℝ) (j : ℕ) (C : ℝ) (hC : ∀ z ∈ originComplement, ‖z‖ ≤ 1 → scaledJetNormSq j f z ≤ C * (‖z‖ ^ a) ^ 2) :
    ScaledDerivBoundNearOrigin a j (√C) f := by
  intro z hz hz1
  have hO : z ∈ originComplement := hz
  have hell : ‖z‖ ≤ lengthScale z := by
    have := ((Fact.out : ScaleFunctionsProperties).2.2.2.1 z hO).2.1
    rwa [min_eq_left hz1] at this
  have h1 : ‖z‖ ^ j * iteratedFDerivNorm j f z ≤ lengthScale z ^ j * iteratedFDerivNorm j f z :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hell j) (norm_nonneg _)
  have h2 : lengthScale z ^ j * iteratedFDerivNorm j f z ≤ √(scaledJetNormSq j f z) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (sq_scaled_norm_iteratedFDeriv_le_scaledJetNormSq f j z))
  have h3 : √(scaledJetNormSq j f z) ≤ √(C * (‖z‖ ^ a) ^ 2) := Real.sqrt_le_sqrt (hC z hO hz1)
  rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg (norm_nonneg _) _)] at h3
  exact h1.trans (h2.trans h3)

theorem scaledDerivBoundNearOrigin_mono {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A} {a C C' : ℝ} {j : ℕ}
    (h : ScaledDerivBoundNearOrigin a j C f) (hC : C ≤ C') : ScaledDerivBoundNearOrigin a j C' f := fun z hz hz1 =>
  (h z hz hz1).trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (norm_nonneg _) _))

theorem one_eq_smul_sub_smul_I_mul (z : ℂ) (hz : z ≠ 0) :
    (1 : ℂ) = (z.re / ‖z‖ ^ 2) • z - (z.im / ‖z‖ ^ 2) • (Complex.I * z) := by
  have h : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hp : 0 < ‖z‖ ^ 2 := by have := norm_pos_iff.2 hz; positivity
  apply Complex.ext <;> simp only [Complex.sub_re, Complex.add_re, Complex.smul_re, Complex.smul_im, Complex.sub_im, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, smul_eq_mul] <;> field_simp <;> nlinarith [h]

theorem complexI_eq_smul_add_smul_I_mul (z : ℂ) (hz : z ≠ 0) :
    Complex.I = (z.im / ‖z‖ ^ 2) • z + (z.re / ‖z‖ ^ 2) • (Complex.I * z) := by
  have h : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hp : 0 < ‖z‖ ^ 2 := by have := norm_pos_iff.2 hz; positivity
  apply Complex.ext <;> simp only [Complex.sub_re, Complex.add_re, Complex.smul_re, Complex.smul_im, Complex.sub_im, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, smul_eq_mul] <;> field_simp <;> nlinarith [h]

theorem slowWeight_le_five [Fact ScaleFunctionsProperties] (z : ℂ) (h1 : 1 / 4 ≤ ‖z‖) (h2 : ‖z‖ ≤ 1) : slowWeight z ≤ 5 := by
  obtain ⟨hc0, hc1, -, -⟩ := (Fact.out : ScaleFunctionsProperties).2.1 z
  have hpos : 0 < ‖z‖ := by linarith
  have hs : √(1 + ‖z‖ ^ 2) ≤ 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hl0 : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) h2
  have hl1 : 1 - ‖z‖⁻¹ ≤ Real.log ‖z‖ := Real.one_sub_inv_le_log_of_pos hpos
  have hinv : ‖z‖⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ hpos (by norm_num)]; linarith
  unfold slowWeight
  nlinarith [mul_nonneg (sub_nonneg.2 hc1) (neg_nonneg.2 hl0)]

end GaugeTransformationDecay
end MonopoleEquations
