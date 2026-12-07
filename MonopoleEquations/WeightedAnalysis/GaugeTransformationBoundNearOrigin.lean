import MonopoleEquations.WeightedAnalysis.ScaledDerivBoundedConjugation
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace GaugeTransformationDecay
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem contDiffOn_scaledCovariantDeriv (y : Fin 4 → ℝ) {f : ℂ → GaugeAmbientAlgebra 2 2} (hf : ContDiffOn ℝ ∞ f originComplement) :
    ContDiffOn ℝ ∞ (scaledCovariantDeriv y f) originComplement := by
  have hd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z) originComplement := hf.fderiv_of_isOpen isOpen_puncturedPlane (by simp)
  have hn : ContDiffOn ℝ ∞ (fun z : ℂ => ‖z‖) originComplement := fun z hz =>
    (contDiffAt_norm ℝ (ne_zero_of_mem_puncturedPlane hz)).contDiffWithinAt
  have hn0 : ∀ z ∈ originComplement, ‖z‖ ≠ 0 := fun z hz => norm_ne_zero_iff.2 (ne_zero_of_mem_puncturedPlane hz)
  have hre : ContDiffOn ℝ ∞ (fun z : ℂ => z.re / ‖z‖) originComplement :=
    (Complex.reCLM.contDiff.contDiffOn).div hn hn0
  have him : ContDiffOn ℝ ∞ (fun z : ℂ => z.im / ‖z‖) originComplement :=
    (Complex.imCLM.contDiff.contDiffOn).div hn hn0
  have hK : ContDiffOn ℝ ∞ (fun z => commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) (f z)) originComplement :=
    (commutatorCLM _).contDiff.comp_contDiffOn hf
  have e : scaledCovariantDeriv y f = fun z => (‖z‖ • fderiv ℝ f z 1 + (z.im / ‖z‖) • commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) (f z),
      ‖z‖ • fderiv ℝ f z Complex.I - (z.re / ‖z‖) • commutatorCLM (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y)) (f z)) := by
    funext z; simp [scaledCovariantDeriv, commutatorCLM_apply]
  rw [e]
  exact ((hn.smul (hd.clm_apply contDiffOn_const)).add (him.smul hK)).prodMk
    ((hn.smul (hd.clm_apply contDiffOn_const)).sub (hre.smul hK))

theorem gaugeTransformation_eq_toAmbientAlgebraCLM {D : CouplingPath} (g : D.FibreAlgebraSectionSpace) : gaugeTransformation g = fun z => toAmbientAlgebraCLM (fibreAlgebraFunction g z) := funext fun z => (toAmbientAlgebraCLM_apply _).symm

theorem isScaledDerivBounded_gaugeTransformation [Fact TipParallelSectionProperties] [Fact ScaledDerivBoundedCalculus] {D : CouplingPath} (hD : D.IsAdmissible) (g : D.FibreAlgebraSectionSpace) : IsScaledDerivBounded 0 (gaugeTransformation g) := by
  rw [gaugeTransformation_eq_toAmbientAlgebraCLM]; exact isScaledDerivBounded_clm_comp toAmbientAlgebraCLM (((Fact.out : TipParallelSectionProperties) D hD).2.2.2.2.2.1 g).1

theorem connectionWeight_le [Fact ScaleFunctionsProperties] [Fact WeightProperties] {z : ℂ} (hz : z ∈ originComplement) :
    connectionWeight z ≤ (4 : ℝ) ^ (1 / 10 : ℝ) * ‖z‖ ^ (1 / 10 : ℝ) := by
  have hW : 1 ≤ coshWeight z := one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _)
  have hs : 1 ≤ √(coshWeight z) := Real.one_le_sqrt.2 hW
  have hl0 : 0 ≤ doubledLengthScale z := ((Fact.out : WeightProperties).2.2.2.2.2.1 z).2.2.2.1.le
  have h2z : (2 : ℂ) * z ∈ originComplement := mul_ne_zero two_ne_zero (ne_zero_of_mem_puncturedPlane hz)
  have hl : doubledLengthScale z ≤ 4 * ‖z‖ := by
    have := ((Fact.out : ScaleFunctionsProperties).2.2.2.1 (2 * z) h2z).1
    rw [norm_mul, Complex.norm_two] at this
    unfold doubledLengthScale; linarith
  have h1 : connectionWeight z ≤ doubledLengthScale z ^ (1 / 10 : ℝ) := by
    unfold connectionWeight
    exact mul_le_of_le_one_left (Real.rpow_nonneg hl0 _) (inv_le_one_of_one_le₀ hs)
  calc connectionWeight z ≤ doubledLengthScale z ^ (1 / 10 : ℝ) := h1
    _ ≤ (4 * ‖z‖) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow hl0 hl (by norm_num)
    _ = _ := Real.mul_rpow (by norm_num) (norm_nonneg _)

theorem exists_boundNearOrigin_scaledCovariantDeriv_gaugeTransformation [Fact TipParallelSectionProperties] [Fact FieldComponentProperties] [Fact ScaleFunctionsProperties] [Fact WeightProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightClassProperties] [Fact ScaledJetCalculus]
    {D : CouplingPath} (hD : D.IsAdmissible) (g : D.FibreAlgebraSectionSpace) (hc : scalarPart g = 1) (s : ℝ) (j : ℕ) :
    ∃ C, ScaledDerivBoundNearOrigin (1 / 10) j C (scaledCovariantDeriv (D.torusParameter s) (gaugeTransformation g)) := by
  have hFsm : ContDiffOn ℝ ∞ (gaugeTransformation g) originComplement := (isScaledDerivBounded_gaugeTransformation hD g).contDiffOn
  have hNsm := contDiffOn_scaledCovariantDeriv (D.torusParameter s) hFsm
  have hR : IsScaledDerivBounded 0 (conjugatedCovariantDerivNearTip (D.torusParameter s) (fun x => toAmbientAlgebraCLM (g.2.1 x))) := isScaledDerivBounded_conjugatedCovariantDerivNearTip _ (isScaledDerivBounded_clm_comp toAmbientAlgebraCLM (g.2.2.1 0))
  obtain ⟨CR, hCR⟩ := hR.scaledJetNormSq_le j
  have hωwt : IsWeight connectionWeight := (Fact.out : WeightProperties).2.2.1
  have JC := (Fact.out : ScaledJetCalculus) (GaugeAmbientAlgebra 2 2 × GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2 × GaugeAmbientAlgebra 2 2) (GaugeAmbientAlgebra 2 2 × GaugeAmbientAlgebra 2 2) j
  obtain ⟨Cw, hCw⟩ := JC.2.2.2.2.2.2 connectionWeight hωwt
  have hcont : ContinuousOn (scaledJetNormSq j (scaledCovariantDeriv (D.torusParameter s) (gaugeTransformation g))) originComplement := (JC.1 _ hNsm).1
  set K : Set ℂ := {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hKc : IsCompact K := by
    have : K = Metric.closedBall (0 : ℂ) 1 ∩ {z | 1 / 2 ≤ ‖z‖} := by
      ext z; simp [K, and_comm]
    rw [this]
    exact (isCompact_closedBall 0 1).inter_right (isClosed_le continuous_const continuous_norm)
  have hKO : K ⊆ originComplement := fun z hz => by
    have : z ≠ 0 := fun h => by simp [K, h] at hz; linarith
    exact this
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hcont.mono hKO)
  set c4 : ℝ := (4 : ℝ) ^ (1 / 10 : ℝ)
  set Ct := max Cw 0 * max CR 0 * c4 ^ 2 + 4 * max M 0
  refine ⟨√Ct, scaledDerivBoundNearOrigin_of_scaledJetNormSq_le _ _ j Ct fun z hz hz1 => ?_⟩
  have hr0 : 0 ≤ ‖z‖ ^ (1 / 10 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  have hA : 0 ≤ max Cw 0 * max CR 0 * c4 ^ 2 * (‖z‖ ^ (1 / 10 : ℝ)) ^ 2 := by positivity
  have hB : 0 ≤ 4 * max M 0 * (‖z‖ ^ (1 / 10 : ℝ)) ^ 2 := by positivity
  rcases lt_or_ge ‖z‖ (1 / 2) with h2 | h2
  · have hU : originComplement ∩ Metric.ball (0 : ℂ) (1 / 2) ∈ 𝓝 z :=
      (isOpen_puncturedPlane.inter Metric.isOpen_ball).mem_nhds ⟨hz, by simpa using h2⟩
    have hev : scaledCovariantDeriv (D.torusParameter s) (gaugeTransformation g) =ᶠ[𝓝 z] fun x => connectionWeight x • conjugatedCovariantDerivNearTip (D.torusParameter s) (fun x => toAmbientAlgebraCLM (g.2.1 x)) x := by
      filter_upwards [hU] with x hx
      exact scaledCovariantDeriv_gaugeTransformation_of_norm_lt_half hD g hc s (ne_zero_of_mem_puncturedPlane hx.1) (by simpa using hx.2)
    have e := JC.2.1 _ _ z hev
    have h1 := (hCw _ hR.contDiffOn z hz).1
    have h2' : scaledJetNormSq j (conjugatedCovariantDerivNearTip (D.torusParameter s) (fun x => toAmbientAlgebraCLM (g.2.1 x))) z ≤ max CR 0 := by
      have := hCR z hz; simp only [mul_zero, Real.rpow_zero, mul_one] at this
      exact this.trans (le_max_left _ _)
    have hj0 : 0 ≤ scaledJetNormSq j (conjugatedCovariantDerivNearTip (D.torusParameter s) (fun x => toAmbientAlgebraCLM (g.2.1 x))) z := (JC.1 _ hR.contDiffOn).2 z |>.1
    have hω0 : 0 ≤ connectionWeight z := (hωwt.pos z hz).le
    have hω := connectionWeight_le hz
    have hω2 : connectionWeight z ^ 2 ≤ c4 ^ 2 * (‖z‖ ^ (1 / 10 : ℝ)) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hω0 hω 2
    rw [e]
    calc scaledJetNormSq j (fun x => connectionWeight x • conjugatedCovariantDerivNearTip (D.torusParameter s) (fun x => toAmbientAlgebraCLM (g.2.1 x)) x) z
        ≤ Cw * connectionWeight z ^ 2 * scaledJetNormSq j (conjugatedCovariantDerivNearTip (D.torusParameter s) (fun x => toAmbientAlgebraCLM (g.2.1 x))) z := h1
      _ ≤ max Cw 0 * connectionWeight z ^ 2 * scaledJetNormSq j (conjugatedCovariantDerivNearTip (D.torusParameter s) (fun x => toAmbientAlgebraCLM (g.2.1 x))) z := by
          gcongr; exact le_max_left _ _
      _ ≤ max Cw 0 * (c4 ^ 2 * (‖z‖ ^ (1 / 10 : ℝ)) ^ 2) * max CR 0 := by gcongr
      _ = max Cw 0 * max CR 0 * c4 ^ 2 * (‖z‖ ^ (1 / 10 : ℝ)) ^ 2 := by ring
      _ ≤ Ct * (‖z‖ ^ (1 / 10 : ℝ)) ^ 2 := by rw [add_mul]; linarith
  · have hzK : z ∈ K := ⟨h2, hz1⟩
    have hle : scaledJetNormSq j (scaledCovariantDeriv (D.torusParameter s) (gaugeTransformation g)) z ≤ max M 0 :=
      (le_abs_self _).trans ((hM z hzK).trans (le_max_left _ _))
    have hp : ‖z‖ ≤ ‖z‖ ^ (1 / 10 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_ge (by linarith : 0 < ‖z‖) hz1 (by norm_num : (1 / 10 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    have hq : 1 / 4 ≤ (‖z‖ ^ (1 / 10 : ℝ)) ^ 2 := by nlinarith
    have hM0 : 0 ≤ max M 0 := le_max_right _ _
    calc scaledJetNormSq j (scaledCovariantDeriv (D.torusParameter s) (gaugeTransformation g)) z ≤ max M 0 := hle
      _ ≤ 4 * max M 0 * (‖z‖ ^ (1 / 10 : ℝ)) ^ 2 := by nlinarith
      _ ≤ Ct * (‖z‖ ^ (1 / 10 : ℝ)) ^ 2 := by rw [add_mul]; linarith

theorem exists_boundNearOrigin_gaugeTransformation [Fact TipParallelSectionProperties] [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] {D : CouplingPath} (hD : D.IsAdmissible) (g : D.FibreAlgebraSectionSpace) (j : ℕ) :
    ∃ C, ScaledDerivBoundNearOrigin 0 j C (gaugeTransformation g) := by
  obtain ⟨C, hC⟩ := (isScaledDerivBounded_gaugeTransformation hD g).scaledJetNormSq_le j
  refine ⟨√C, scaledDerivBoundNearOrigin_of_scaledJetNormSq_le _ _ j C fun z hz _ => ?_⟩
  have := hC z hz
  simp only [mul_zero, Real.rpow_zero, mul_one, one_pow] at this ⊢
  exact this

end GaugeTransformationDecay
end MonopoleEquations
