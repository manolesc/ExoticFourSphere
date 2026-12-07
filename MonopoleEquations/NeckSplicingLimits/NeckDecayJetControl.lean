import MonopoleEquations.NeckSplicingLimits.BlowUpSequencesEnergyAtoms
import MonopoleEquations.BubblingCompactness.JetDensityInequalities
import MonopoleEquations.ConnectionsAndCurvature.SelfDualDecompositionIdentities
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusBallVolume
variable {r s : ℕ}

theorem iteratedCovariantDerivNormSq_zero {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W)
    (u : RealFourSpace → W) (x : RealFourSpace) : iteratedCovariantDerivNormSq e Γ 0 u x = ‖u x‖ ^ 2 := by
  simp [iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong]

theorem sq_norm_fieldStrength_eq_sum (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) :
    ‖fieldStrength e A x‖ ^ 2 = ∑ a, ∑ b, ‖fieldStrength e A x a b‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun a _ => PiLp.norm_sq_eq_of_L2 _ _

theorem annulus_subset_ball (z : RealFourSpace) (a b : ℝ) : annulus z a b ⊆ ball z b := fun _ h => h.1

theorem measurableSet_annulus (z : RealFourSpace) (a b : ℝ) : MeasurableSet (annulus z a b) :=
  measurableSet_ball.diff measurableSet_closedBall

theorem isOpen_annulus (z : RealFourSpace) (a b : ℝ) : IsOpen (annulus z a b) :=
  isOpen_ball.sdiff isClosed_closedBall

theorem toReal_volume_ball_eq_pow_mul (z : RealFourSpace) {b : ℝ} (hb : 0 ≤ b) :
    (volume (ball z b)).toReal = b ^ 4 * (volume (ball (0 : RealFourSpace) 1)).toReal := by
  rw [Measure.addHaar_ball volume z hb, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

theorem integral_annulus_le_antiSelfDualEnergy [Fact TwoFormDecomposition] [Fact GaugeConnectionIdentities] {C : ℕ → ℝ → ℝ} {K : ℕ → ℝ} {e : Frame}
    {A : GaugePotential r s} {U : Set RealFourSpace} {j : ℕ → RealFourSpace → ℝ} {z : RealFourSpace} {a b : ℝ} (hc : JetDensityControl C K e A U j)
    (hb : 0 < b) (hU : ball z (2 * b) ⊆ U) :
    (∫ y in annulus z a b, j 0 y) ≤ K 0 * b + K 0 ^ 2 * (b ^ 4 * (volume (ball (0 : RealFourSpace) 1)).toReal) +
      ∫ y in annulus z a b, antiSelfDualEnergyDensity e A y := by
  have hGC := (Fact.out : GaugeConnectionIdentities).adjointConnection_isMetricOn_and_curvature (hc.jetDensityInequalities 0).frame_isSmoothOn hc.contDiffOn
  have hFc : ContinuousOn (fieldStrength e A) U := hGC.2.1.continuousOn
  have hbU : ball z b ⊆ U := (ball_subset_ball (by linarith)).trans hU
  have hS : annulus z a b ⊆ U := (annulus_subset_ball z a b).trans hbU
  have hdom : ∀ x ∈ U, ‖fieldStrength e A x‖ ^ 2 ≤ j 0 x := fun x hx => by
    have := hc.iteratedDerivNormSq_fieldStrength_le 0 x hx
    simp only [iteratedCovariantDerivNormSq_zero] at this
    rw [sq_norm_fieldStrength_eq_sum]; exact this
  have hsplit : ∀ x, ‖fieldStrength e A x‖ ^ 2 = ‖selfDualFieldStrength e A x‖ ^ 2 + antiSelfDualEnergyDensity e A x := fun x =>
    ((Fact.out : TwoFormDecomposition).eq_selfDual_add_antiSelfDual_of_skew (W := InfinitesimalGaugeAlgebra r s) (fieldStrength e A x) (hGC.2.2.2.1 x)).2.1
  have hjU := hc.integrableOn_and_integral_le.1
  have hF2m : ContinuousOn (fun x => ‖fieldStrength e A x‖ ^ 2) U := (hFc.norm).pow 2
  have hEm : ContinuousOn (fun x => antiSelfDualEnergyDensity e A x) U :=
    (((antiSelfDualComponents (InfinitesimalGaugeAlgebra r s)).continuous.comp_continuousOn hFc).norm).pow 2
  have hF2int : IntegrableOn (fun x => ‖fieldStrength e A x‖ ^ 2) (ball z b) := by
    refine Integrable.mono' (hjU.mono_set hbU) ((hF2m.mono hbU).aestronglyMeasurable measurableSet_ball) ?_
    refine ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_
    rw [Real.norm_of_nonneg (by positivity)]; exact hdom x (hbU hx)
  have hEint : IntegrableOn (fun x => antiSelfDualEnergyDensity e A x) (annulus z a b) := by
    refine Integrable.mono' (hjU.mono_set hS) ((hEm.mono hS).aestronglyMeasurable (measurableSet_annulus z a b)) ?_
    refine ae_restrict_of_forall_mem (measurableSet_annulus z a b) fun x hx => ?_
    have h0 : 0 ≤ antiSelfDualEnergyDensity e A x := by unfold antiSelfDualEnergyDensity; positivity
    rw [Real.norm_of_nonneg h0]
    have := hsplit x; have := hdom x (hS hx); nlinarith [sq_nonneg ‖selfDualFieldStrength e A x‖]
  have hdint : IntegrableOn (fun x => j 0 x - ‖fieldStrength e A x‖ ^ 2) (ball z b) :=
    (hjU.mono_set hbU).sub hF2int
  have h1 : (∫ y in annulus z a b, (j 0 y - ‖fieldStrength e A y‖ ^ 2)) ≤
      ∫ y in ball z b, (j 0 y - ‖fieldStrength e A y‖ ^ 2) := by
    refine setIntegral_mono_set hdint ?_ (Eventually.of_forall (annulus_subset_ball z a b))
    exact ae_restrict_of_forall_mem measurableSet_ball fun x hx => sub_nonneg.2 (hdom x (hbU hx))
  have h2 := hc.integral_ball_sub_normSq_le z b hb hU
  have h3 : (∫ y in annulus z a b, j 0 y) = (∫ y in annulus z a b, (j 0 y - ‖fieldStrength e A y‖ ^ 2)) +
      ∫ y in annulus z a b, ‖fieldStrength e A y‖ ^ 2 := by
    rw [← integral_add ((hdint.mono_set (annulus_subset_ball z a b))) (hF2int.mono_set (annulus_subset_ball z a b))]
    simp
  have hfin : volume (annulus z a b) < ⊤ := (measure_mono (annulus_subset_ball z a b)).trans_lt measure_ball_lt_top
  have hcint : IntegrableOn (fun _ => K 0 ^ 2) (annulus z a b) := integrableOn_const hfin.ne
  have h4 : (∫ y in annulus z a b, ‖fieldStrength e A y‖ ^ 2) ≤ ∫ y in annulus z a b, (K 0 ^ 2 + antiSelfDualEnergyDensity e A y) := by
    refine setIntegral_mono_on (hF2int.mono_set (annulus_subset_ball z a b)) (hcint.add hEint)
      (measurableSet_annulus z a b) fun x hx => ?_
    rw [hsplit x]
    have := hc.norm_selfDualCurvature_le x (hS hx)
    have : ‖selfDualFieldStrength e A x‖ ^ 2 ≤ K 0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    linarith
  have h5 : (∫ y in annulus z a b, (K 0 ^ 2 + antiSelfDualEnergyDensity e A y)) =
      (volume (annulus z a b)).toReal * K 0 ^ 2 + ∫ y in annulus z a b, antiSelfDualEnergyDensity e A y := by
    rw [integral_add hcint hEint, setIntegral_const, smul_eq_mul]; rfl
  have h6 : (volume (annulus z a b)).toReal ≤ b ^ 4 * (volume (ball (0 : RealFourSpace) 1)).toReal := by
    rw [← toReal_volume_ball_eq_pow_mul z hb.le]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (annulus_subset_ball z a b))
  have h7 : (volume (annulus z a b)).toReal * K 0 ^ 2 ≤ K 0 ^ 2 * (b ^ 4 * (volume (ball (0 : RealFourSpace) 1)).toReal) := by
    nlinarith [sq_nonneg (K 0)]
  linarith

end AnnulusBallVolume
open AnnulusBallVolume

theorem neckDecayUnderJetControl_holds [Fact HoleFillingUnderJetControl] [Fact AnnulusJetDecay] [Fact JetInequalitiesRestrictLocalLimit] [Fact TwoFormDecomposition]
    [Fact GaugeConnectionIdentities] : NeckDecayUnderJetControl := by
  intro r s C K
  obtain ⟨β, C₁, hβ, hHole⟩ := (Fact.out : HoleFillingUnderJetControl) r s C K
  obtain ⟨εN, δ, hεN, hδ, -, hk⟩ := (Fact.out : AnnulusJetDecay) (K 2) (K 0) C₁ 1 C one_pos
  obtain ⟨C', hC', hN⟩ := hk 0
  set volBall := (volume (ball (0 : RealFourSpace) 1)).toReal with hvol
  have hV1n : 0 ≤ volBall := ENNReal.toReal_nonneg
  set M := |K 0| + K 0 ^ 2 * volBall + 1 with hM
  have hM1 : 1 ≤ M := by
    have := abs_nonneg (K 0)
    have : 0 ≤ K 0 ^ 2 * volBall := by positivity
    linarith
  set m := min 1 (min β εN) with hm
  have hm0 : 0 < m := lt_min one_pos (lt_min hβ hεN)
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmβ : m ≤ β := (min_le_right _ _).trans (min_le_left _ _)
  have hmN : m ≤ εN := (min_le_right _ _).trans (min_le_right _ _)
  have hMpos : 0 < M := by linarith
  set ε := m / M with hε
  have hε0 : 0 < ε := div_pos hm0 hMpos
  have hεm : ε ≤ m := div_le_self hm0.le hM1
  have hMε : M * ε = m := by rw [hε]; field_simp
  refine ⟨ε, δ, C', hε0, hδ, hC', ?_⟩
  intro e A U j z a b hc ha hbε hU hE y hy1 hy2
  have hb : 0 < b := by have := norm_nonneg (y - z); linarith
  have hb1 : b ≤ 1 := hbε.trans (hεm.trans hm1)
  have hsub : annulus z a b ⊆ U := (annulus_subset_ball z a b).trans ((ball_subset_ball (by linarith)).trans hU)
  have hint := integral_annulus_le_antiSelfDualEnergy (a := a) hc hb hU
  have hb4 : b ^ 4 ≤ b := by
    calc b ^ 4 ≤ b ^ 1 := pow_le_pow_of_le_one hb.le hb1 (by norm_num)
      _ = b := pow_one b
  have hI : (∫ y in annulus z a b, j 0 y) ≤ m := by
    rw [← hMε]
    have h1 : K 0 * b ≤ |K 0| * ε := (le_abs_self _ |>.trans_eq rfl) |> fun h =>
      (mul_le_mul_of_nonneg_right h hb.le).trans (mul_le_mul_of_nonneg_left hbε (abs_nonneg _))
    have h2 : K 0 ^ 2 * (b ^ 4 * volBall) ≤ K 0 ^ 2 * volBall * ε := by
      have : b ^ 4 * volBall ≤ ε * volBall := mul_le_mul_of_nonneg_right (hb4.trans hbε) hV1n
      nlinarith [sq_nonneg (K 0)]
    rw [hM]; nlinarith
  have hole := hHole e A U j z a b hc ha (hbε.trans (hεm.trans hmβ))
    ((ball_subset_ball (by linarith)).trans hU) (hI.trans hmβ)
  have hfr : FrameBoundedOn e (annulus z a b) 2 (K 2) := fun x hx => hc.frameBoundedOn 2 x (hsub hx)
  have hbo : JetDensityInequalities C 0 e (annulus z a b) (K 0) j :=
    (Fact.out : JetInequalitiesRestrictLocalLimit) C 0 (K 0) e j U |>.1 (hc.jetDensityInequalities 0) _ hsub (isOpen_annulus z a b) 0 le_rfl _ le_rfl
  have := hN e j z a b ha hb1 hfr hbo (hc.integrableOn_and_integral_le.1.mono_set hsub) (hI.trans hmN) hole y hy1 hy2
  simpa [neckWeight] using this

instance instFactNeckControl
    [Fact HoleFillingUnderJetControl] [Fact AnnulusJetDecay] [Fact JetInequalitiesRestrictLocalLimit] [Fact TwoFormDecomposition] [Fact GaugeConnectionIdentities] :
    Fact NeckDecayUnderJetControl := ⟨neckDecayUnderJetControl_holds⟩

end MonopoleEquations
