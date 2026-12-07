import MonopoleEquations.AreaEstimates.GluingHypotheses
import MonopoleEquations.CuspNeckDensities.CollarStretchProperties
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TransverseCoordinateReflection
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing MonopoleEquations.BubbleGluing.BaseGeometryConditions MonopoleEquations.CollarStretch

def transverseCoord (P : LengthIndependentData) (x : ℂ) : ℝ := x.re + P.baseModulus / 2 * P.twists.angularTwist x.im

lemma angularTwist_add_nat_mul_two_pi (P : LengthIndependentData) (θ : ℝ) (n : ℕ) : P.twists.angularTwist (θ + n * (2 * π)) = P.twists.angularTwist θ + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [show θ + (n + 1) * (2 * π) = θ + n * (2 * π) + 2 * π by ring, P.twists.angularTwist_add_two_pi, ih]
    ring

lemma angularTwist_add_int_mul_two_pi (P : LengthIndependentData) (θ : ℝ) (n : ℤ) : P.twists.angularTwist (θ + n * (2 * π)) = P.twists.angularTwist θ + n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact_mod_cast angularTwist_add_nat_mul_two_pi P θ m
  · have h := angularTwist_add_nat_mul_two_pi P (θ - m * (2 * π)) m
    rw [sub_add_cancel] at h
    push_cast
    rw [show θ + -(m : ℝ) * (2 * π) = θ - m * (2 * π) by ring]
    linarith

lemma constant_bounds_of_isAdmissible {P : LengthIndependentData} (hok : P.IsAdmissible) (hpun : PunctureEstimatesHold) : 0 < P.basePuncture ∧ P.basePuncture ≤ 1 ∧ 2 < P.halfBaseModulus ∧ 0 < P.bumpRadius ∧
    1 ≤ P.sliceParam ∧ 10 < P.baseModulus := by
  have hl : 10 < P.baseModulus := by
    have := hok.hundred_mul_terminalDepth_add_lengthOffset_le; have := hok.twenty_le_initialDepth; have := hok.one_le_lengthOffset; have := hok.initialDepth_add_two_le_terminalDepth; linarith
  have hp := (hpun P.baseModulus hl).puncturePos_bounds
  have he : Real.exp (-(2 * P.baseModulus)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine ⟨lt_of_lt_of_le (by positivity) hp.1, hp.2.trans he, ?_, ?_, hok.one_le_neckShift, hl⟩
  · simp only [LengthIndependentData.halfBaseModulus]; linarith
  · simp only [LengthIndependentData.bumpRadius]; linarith

lemma complexCoordinate_eq_of_six_le {P : LengthIndependentData} (hL : P.IsStationaryAfterSix) {τ B : ℝ} (hτ : 6 ≤ τ) (x : ℂ) :
    P.complexCoordinate τ B x = (periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B (transverseCoord P x) : ℝ) +
      (x.im + 4 * π / 3 * (1 - quasiPeriodicStep P.basePuncture P.halfBaseModulus (transverseCoord P x)) : ℝ) * I :=
  (hL 0 τ B hτ).2.2 x

lemma re_complexCoordinate_of_six_le {P : LengthIndependentData} (hL : P.IsStationaryAfterSix) {τ B : ℝ} (hτ : 6 ≤ τ) (x : ℂ) :
    (P.complexCoordinate τ B x).re = periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B (transverseCoord P x) := by
  rw [complexCoordinate_eq_of_six_le hL hτ]; simp

lemma transverseCoord_reflection (P : LengthIndependentData) (x : ℂ) : transverseCoord P (P.reflection x) = -transverseCoord P x ∧ (P.reflection x).im = x.im := by
  simp [transverseCoord, LengthIndependentData.reflection]; ring

lemma complexCoordinate_reflection {P : LengthIndependentData} (hL : P.IsStationaryAfterSix) (hs : 0 < P.basePuncture) (hsP : P.basePuncture ≤ P.halfBaseModulus) {τ B : ℝ} (hτ : 6 ≤ τ) (x : ℂ) :
    P.complexCoordinate τ B (P.reflection x) = -conj (P.complexCoordinate τ B x) +
      ((4 * π / 3 * (2 * quasiPeriodicStep P.basePuncture P.halfBaseModulus (transverseCoord P x) - 1) : ℝ) : ℂ) * I := by
  rw [complexCoordinate_eq_of_six_le hL hτ, complexCoordinate_eq_of_six_le hL hτ, (transverseCoord_reflection P x).1, (transverseCoord_reflection P x).2, periodicCollarStretch_one_neg P.sliceParam hs hsP, quasiPeriodicStep_neg hs hsP]
  apply Complex.ext <;>
    simp only [add_re, add_im, neg_re, neg_im, conj_re, conj_im, ofReal_re, ofReal_im, mul_re, mul_im,
      I_re, I_im] <;> ring

lemma strictMono_periodicCollarStretch {P : LengthIndependentData} (hok : P.IsAdmissible) {B : ℝ} (hB : P.baseBound ≤ B) : StrictMono (periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B) :=
  strictMono_of_deriv_pos (hok.isSmoothDiffeoFamily_collarStretch.2 1 B zero_le_one le_rfl (by linarith))

lemma periodicCollarStretch_half_basePuncture {P : LengthIndependentData} (hs : 0 < P.basePuncture) (hsP : P.basePuncture ≤ P.halfBaseModulus) (B : ℝ) :
    periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B (P.basePuncture / 2) = P.basePuncture / 2 + B / 2 := by
  rw [periodicCollarStretch_one_eq_add_of_le_of_le P.sliceParam hs hsP 0 (by simp) (by push_cast; linarith)]
  push_cast; ring

lemma periodicCollarStretch_basePuncture_div_fortyEight {P : LengthIndependentData} (hs : 0 < P.basePuncture) (hsP : P.basePuncture ≤ P.halfBaseModulus) (B : ℝ) :
    periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B (P.basePuncture / 48) = P.collarLength B / π * TubeModelGeometry.arctanSinh 1 := by
  have h48 : |P.basePuncture / 48| ≤ P.basePuncture / 4 := by rw [abs_of_pos (by positivity)]; linarith
  rw [periodicCollarStretch_one_eq_of_abs_sub_le P.sliceParam hs hsP 0 (by push_cast; simp only [zero_mul, sub_zero]; linarith [h48]) B]
  push_cast
  simp only [zero_mul, sub_zero, zero_add]
  rw [collarStretch_eq_scaledArctanSinh_of_abs_le hs _ _ h48]
  simp only [scaledArctanSinh, LengthIndependentData.collarLength]
  rw [show 48 * (P.basePuncture / 48) / P.basePuncture = 1 by field_simp]

lemma abs_lt_half_basePuncture_of_abs_stretch_le {P : LengthIndependentData} (hok : P.IsAdmissible) (hs : 0 < P.basePuncture) (hsP : P.basePuncture ≤ P.halfBaseModulus) (hR : 0 < P.bumpRadius)
    (hss : 1 ≤ P.sliceParam) {B : ℝ} (hB : P.baseBound ≤ B) (u : ℝ)
    (h : |periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B u| ≤ P.collarLength B / 2 - P.collarMargin) : |u| < P.basePuncture / 2 := by
  have hsm := strictMono_periodicCollarStretch hok hB
  have hv := periodicCollarStretch_half_basePuncture (P := P) hs hsP B
  have hm : P.collarLength B / 2 - P.collarMargin < P.basePuncture / 2 + B / 2 := by
    simp only [LengthIndependentData.collarLength, LengthIndependentData.collarMargin, LengthIndependentData.halfBaseModulus]; linarith
  have hh := abs_le.1 h
  rw [abs_lt]; constructor
  · by_contra hc; push Not at hc
    have h1 := hsm.monotone hc
    rw [periodicCollarStretch_one_neg P.sliceParam hs hsP, hv] at h1
    linarith
  · by_contra hc; push Not at hc
    have h1 := hsm.monotone hc
    rw [hv] at h1
    linarith

lemma exists_eq_collarMap_add_latticePoint (P : LengthIndependentData) (hs : 0 < P.basePuncture) (x : ℂ) (j : ℤ) (h : |transverseCoord P x - j * P.halfBaseModulus| ≤ P.basePuncture / 48) :
    ∃ θ n, |n| ≤ 1 ∧ x = P.collarMap (θ, n) + rectangularLatticePoint P.baseModulus 0 j := by
  refine ⟨(x.im - 2 * π * j) / 2, (transverseCoord P x - j * P.halfBaseModulus) * 48 / P.basePuncture, ?_, ?_⟩
  · rw [abs_div, abs_mul, abs_of_pos hs, div_le_one hs]
    norm_num; linarith
  · have hg := angularTwist_add_int_mul_two_pi P x.im (-j)
    have e : 2 * ((x.im - 2 * π * j) / 2) = x.im + ((-j : ℤ) : ℝ) * (2 * π) := by push_cast; ring
    apply Complex.ext
    · simp only [LengthIndependentData.collarMap, rectangularLatticePoint, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, intCast_re, intCast_im]
      rw [e, hg]
      simp only [transverseCoord, LengthIndependentData.halfBaseModulus]; push_cast; field_simp; simp; ring
    · simp only [LengthIndependentData.collarMap, rectangularLatticePoint, add_im, ofReal_re, mul_im, I_re, I_im, ofReal_im, intCast_re, intCast_im]
      push_cast; simp; ring

lemma eventually_quasiPeriodicStep_eq_const (P : LengthIndependentData) (hs : 0 < P.basePuncture) (hsP : P.basePuncture ≤ P.halfBaseModulus) (u : ℝ)
    (h : ∀ j : ℤ, P.basePuncture / 48 < |u - j * P.halfBaseModulus|) : ∃ c : ℝ, ∀ᶠ v in 𝓝 u, quasiPeriodicStep P.basePuncture P.halfBaseModulus v = c := by
  have hP0 : 0 < P.halfBaseModulus := by linarith
  set j := ⌊u / P.halfBaseModulus⌋
  have h1 : (j : ℝ) * P.halfBaseModulus ≤ u := by
    have := Int.floor_le (u / P.halfBaseModulus); rwa [le_div_iff₀ hP0] at this
  have h2 : u < (j + 1) * P.halfBaseModulus := by
    have := Int.lt_floor_add_one (u / P.halfBaseModulus); rwa [div_lt_iff₀ hP0] at this
  have h3 : (j : ℝ) * P.halfBaseModulus + P.basePuncture / 48 < u := by
    have := h j; rw [abs_of_nonneg (by linarith)] at this; linarith
  have h4 : u < (j + 1) * P.halfBaseModulus - P.basePuncture / 48 := by
    have := h (j + 1); push_cast at this; rw [abs_of_neg (by linarith)] at this; linarith
  refine ⟨j + 1, ?_⟩
  filter_upwards [Ioo_mem_nhds h3 h4] with v hv
  exact quasiPeriodicStep_eq_add_one_of_le_of_le hs hsP j hv.1.le hv.2.le

lemma contDiff_reflection (P : LengthIndependentData) : ContDiff ℝ ∞ P.reflection := by
  have h1 : ContDiff ℝ ∞ (fun x : ℂ => conj x) := Complex.conjCLE.contDiff
  have h2 : ContDiff ℝ ∞ (fun x : ℂ => ((P.baseModulus * P.twists.angularTwist x.im : ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp (contDiff_const.mul (P.twists.contDiff_angularTwist.comp imCLM.contDiff))
  exact h1.neg.sub h2

lemma continuous_transverseCoord (P : LengthIndependentData) : Continuous (transverseCoord P) :=
  continuous_re.add (continuous_const.mul (P.twists.contDiff_angularTwist.continuous.comp continuous_im))

end MonopoleEquations.TransverseCoordinateReflection

namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.BubbleGluing MonopoleEquations.BubbleGluing.BaseGeometryConditions MonopoleEquations.CollarStretch MonopoleEquations.TransverseCoordinateReflection

theorem reflectionConditions [Fact DepthParameterHypotheses] [Fact GluingDictionary] [Fact LateTimeIndependence] [Fact PunctureEstimatesHold] [Fact SmoothDiffeoFamilyClosure] [Fact TwoLogCosecantProfileProperties] :
    ReflectionConditions := by
  intro P g hg C
  have hpar := (Fact.out : DepthParameterHypotheses) P g hg
  have hdi := (Fact.out : GluingDictionary) P g hg
  have hL := (Fact.out : LateTimeIndependence) P hg.standardHypotheses
  have hok := hg.standardHypotheses.isAdmissible
  obtain ⟨hs, hs1, hbd, hR, hss, hl⟩ := constant_bounds_of_isAdmissible hok (Fact.out : PunctureEstimatesHold)
  have hsP : P.basePuncture ≤ P.halfBaseModulus := by linarith
  have hMN : ∀ z, P.modulusChange P.baseModulus g.depth (P.modulusChange g.depth P.baseModulus z) = z := hdi.contDiff_modulusChange.2.2.1
  have hNM : ∀ x, P.modulusChange g.depth P.baseModulus (P.modulusChange P.baseModulus g.depth x) = x := hdi.contDiff_modulusChange.2.2.2
  have hrefl : ∀ z z', g.IsReflection z z' ↔ P.modulusChange g.depth P.baseModulus z' = P.reflection (P.modulusChange g.depth P.baseModulus z) := hdi.isReflection_iff
  have key : ∀ σ, (P.lengthFamily g).deformationTime ≤ σ → 6 ≤ P.shiftedDepth g.depth σ ∧ P.baseBound ≤ P.interpolatedBound g.depth σ ∧
      P.collarLength (P.interpolatedBound g.depth σ) = P.interpolatedCollarLength g.depth σ ∧ 0 < P.collarLength (P.interpolatedBound g.depth σ) := by
    intro σ hσ
    have hB : P.baseBound ≤ P.interpolatedBound g.depth σ := (hpar.collarLength_spec σ).2.2.1.1
    refine ⟨((hpar.rampTime_spec σ).2.2.1).1 hσ, hB, (hpar.collarLength_spec σ).1, ?_⟩
    have := hok.ten_mul_radius_le_stretchThreshold
    simp only [LengthIndependentData.collarLength, LengthIndependentData.bumpRadius] at this ⊢; linarith
  have hell : ∀ σ, (P.lengthFamily g).deformationTime ≤ σ → π / (P.lengthFamily g).periodScale σ = P.collarLength (P.interpolatedBound g.depth σ) / 2 ∧
      2 * TubeModelGeometry.arctanSinh 1 / (P.lengthFamily g).periodScale σ = P.collarLength (P.interpolatedBound g.depth σ) / π * TubeModelGeometry.arctanSinh 1 ∧
      (P.lengthFamily g).periodScale σ = 2 * π / P.collarLength (P.interpolatedBound g.depth σ) := by
    intro σ hσ
    obtain ⟨-, -, hAB, hpos⟩ := key σ hσ
    have e : (P.lengthFamily g).periodScale σ = 2 * π / P.collarLength (P.interpolatedBound g.depth σ) := by
      show 2 * π / P.interpolatedCollarLength g.depth σ = _; rw [hAB]
    rw [e]
    refine ⟨?_, ?_, rfl⟩ <;> field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ hσ z hz z' hzz'
    obtain ⟨hτ, hB, -, -⟩ := key σ hσ
    rw [hrefl] at hzz'
    have hNz : P.modulusChange g.depth P.baseModulus z ∈ offPunctures P.baseModulus := ((hdi.mem_cuspComplement_iff z).1.1 hz).1
    refine ⟨?_, ?_⟩
    · show P.density _ _ _ (P.modulusChange g.depth P.baseModulus z') = P.density _ _ _ (P.modulusChange g.depth P.baseModulus z)
      rw [hzz']
      exact hg.standardHypotheses.densityProperties.density_reflection _ _ _ (by linarith) (by linarith) _ hNz
    · intro hnc
      have hnc' : ∀ j : ℤ, P.basePuncture / 48 < |transverseCoord P (P.modulusChange g.depth P.baseModulus z) - j * P.halfBaseModulus| := by
        intro j
        by_contra hc; push Not at hc
        obtain ⟨θ, n, hn, hx⟩ := exists_eq_collarMap_add_latticePoint P hs _ j hc
        apply hnc θ n 0 j hn
        have e : P.modulusChange g.depth P.baseModulus (P.collarMapAtDepth g (θ, n) + g.torusLattice 0 j) = P.modulusChange g.depth P.baseModulus z := by
          rw [(hdi.modulusChange_add_lattice 0 j).2, hx]
          simp only [LengthIndependentData.collarMapAtDepth]
          rw [hNM]
        rw [← hMN z, ← e, hMN]
      obtain ⟨c, hc⟩ := eventually_quasiPeriodicStep_eq_const P hs hsP _ hnc'
      have hev : ∀ᶠ y in 𝓝 z, quasiPeriodicStep P.basePuncture P.halfBaseModulus (transverseCoord P (P.modulusChange g.depth P.baseModulus y)) = c :=
        (((continuous_transverseCoord P).comp hdi.contDiff_modulusChange.1.continuous).tendsto z).eventually hc
      refine ⟨fun y => P.modulusChange P.baseModulus g.depth (P.reflection (P.modulusChange g.depth P.baseModulus y)),
        ((4 * π / 3 * (2 * c - 1) : ℝ) : ℂ) * I, ?_, ?_, ?_⟩
      · show P.modulusChange P.baseModulus g.depth (P.reflection (P.modulusChange g.depth P.baseModulus z)) = z'
        rw [← hzz', hMN]
      · exact Filter.Eventually.of_forall fun y =>
          (hdi.contDiff_modulusChange.2.1.comp ((contDiff_reflection P).comp hdi.contDiff_modulusChange.1)).contDiffAt
      · filter_upwards [hev] with y hy
        refine ⟨?_, ?_⟩
        · rw [hrefl, hNM]
        · show P.complexCoordinate _ _ (P.modulusChange g.depth P.baseModulus (P.modulusChange P.baseModulus g.depth (P.reflection (P.modulusChange g.depth P.baseModulus y)))) =
            -conj (P.complexCoordinate _ _ (P.modulusChange g.depth P.baseModulus y)) + _
          rw [hNM, complexCoordinate_reflection hL hs hsP hτ, hy]
  · intro σ hσ z hz z' hzz'
    obtain ⟨hτ, hB, -, -⟩ := key σ hσ
    rw [hrefl] at hzz'
    refine ⟨0, ?_⟩
    show (P.complexCoordinate _ _ (P.modulusChange g.depth P.baseModulus z')).re = -(P.complexCoordinate _ _ (P.modulusChange g.depth P.baseModulus z)).re + _
    rw [hzz', complexCoordinate_reflection hL hs hsP hτ]
    simp
  · intro σ hσ z hz z' hzz' hre
    obtain ⟨hτ, hB, -, -⟩ := key σ hσ
    obtain ⟨he1, he2, -⟩ := hell σ hσ
    rw [hrefl] at hzz'
    rw [he1] at hre
    rw [he2]
    change |(P.complexCoordinate _ _ (P.modulusChange g.depth P.baseModulus z)).re| ≤ _ at hre
    change ((P.complexCoordinate _ _ (P.modulusChange g.depth P.baseModulus z)).re ≥ _ → P.complexCoordinate _ _ (P.modulusChange g.depth P.baseModulus z') = _) ∧
      ((P.complexCoordinate _ _ (P.modulusChange g.depth P.baseModulus z)).re ≤ _ → P.complexCoordinate _ _ (P.modulusChange g.depth P.baseModulus z') = _)
    rw [re_complexCoordinate_of_six_le hL hτ] at hre ⊢
    have hu := abs_lt.1 (abs_lt_half_basePuncture_of_abs_stretch_le hok hs hsP hR hss hB _ hre)
    rw [hzz', complexCoordinate_reflection hL hs hsP hτ]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← periodicCollarStretch_basePuncture_div_fortyEight hs hsP] at h
      have h1 := (strictMono_periodicCollarStretch hok hB).le_iff_le.1 h
      rw [quasiPeriodicStep_eq_add_one_of_le_of_le hs hsP 0 (by simpa using h1) (by push_cast; linarith)]
      push_cast; congr 1; ring
    · rw [← periodicCollarStretch_basePuncture_div_fortyEight hs hsP, ← periodicCollarStretch_one_neg P.sliceParam hs hsP] at h
      have h1 := (strictMono_periodicCollarStretch hok hB).le_iff_le.1 h
      rw [quasiPeriodicStep_eq_add_one_of_le_of_le hs hsP (-1) (by push_cast; linarith) (by push_cast; linarith)]
      change _ = -conj (P.complexCoordinate (P.shiftedDepth g.depth σ) (P.interpolatedBound g.depth σ) (P.modulusChange g.depth P.baseModulus z)) - _
      push_cast; ring
  · intro σ hσ
    obtain ⟨hτ, hB, -, hpos⟩ := key σ hσ
    obtain ⟨he1, -, he3⟩ := hell σ hσ
    have hmg : 0 < P.collarMargin := by simp only [LengthIndependentData.collarMargin, LengthIndependentData.halfBaseModulus] at *; linarith
    refine ⟨?_, ?_⟩
    · intro Zv hZv
      rw [he1] at hZv
      change |Zv.re| ≤ _ - P.collarMargin at hZv
      obtain ⟨gi, hgi⟩ := hg.standardHypotheses.coordinateFamilySpec.isSmoothDiffeoFamily_deformedCoordinate.2.2
      have hDA := @Fact.out SmoothDiffeoFamilyClosure _
      have hbij := ((@hDA (ℝ × ℝ) ℝ ℂ _ _ _ _ _ _ P.admissibleParams (fun p => P.complexCoordinate p.1 p.2) gi
        (fun p => P.complexCoordinate p.1 p.2) gi).2.2.2 (isOpen_lt continuous_const continuous_snd) hgi
        (P.shiftedDepth g.depth σ, P.interpolatedBound g.depth σ) (show P.baseBound - 1 < P.interpolatedBound g.depth σ by linarith)).2.1
      obtain ⟨x, hx⟩ := hbij.2 Zv
      dsimp only at hx
      have hstr := hg.standardHypotheses.densityProperties.density_eq_twoLogCosecantProfile_of_collar (scaleParameter P.constants g.depth) _ hB _ hτ x (by rw [hx]; linarith)
      have hLpos : 0 < g.depth := by
        have := hg.le_depth; have := hok.ten_mul_radius_le_stretchThreshold; simp only [LengthIndependentData.collarLength, LengthIndependentData.bumpRadius, LengthIndependentData.halfBaseModulus] at *; linarith
      refine ⟨P.modulusChange P.baseModulus g.depth x, (hdi.mem_cuspComplement_iff _).2.1.2 ⟨by rw [hNM]; exact hstr.1, by
        rw [hNM, hstr.2.1]; positivity⟩, ?_⟩
      show P.complexCoordinate _ _ (P.modulusChange g.depth P.baseModulus (P.modulusChange P.baseModulus g.depth x)) = Zv
      rw [hNM]; exact hx
    · intro z hz hre
      rw [he1] at hre
      change |(P.complexCoordinate _ _ (P.modulusChange g.depth P.baseModulus z)).re| ≤ _ - P.collarMargin at hre
      have hstr := hg.standardHypotheses.densityProperties.density_eq_twoLogCosecantProfile_of_collar (scaleParameter P.constants g.depth) _ hB _ hτ (P.modulusChange g.depth P.baseModulus z) (by linarith)
      refine ⟨hstr.2.1, ?_⟩
      show P.density _ _ _ (P.modulusChange g.depth P.baseModulus z) = _
      rw [hstr.2.2, he3]
      set A := P.collarLength (P.interpolatedBound g.depth σ)
      set X := (P.complexCoordinate (P.shiftedDepth g.depth σ) (P.interpolatedBound g.depth σ) (P.modulusChange g.depth P.baseModulus z)).re
      have hlc : TwoLogCosecantProfileProperties := Fact.out
      have hXa : |X| < A / 2 := by linarith
      rw [hlc.eq_two_mul_log A (A / 2 - |X|) (by linarith) (by linarith [abs_nonneg X])]
      have e1 : π * (A / 2 - |X|) / A = π / 2 - |π * X / A| := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hpos]; field_simp
      show _ = 2 * Real.log (2 * π / A / 2 / Real.cos (2 * π / A * X / 2)) + P.massConst
      rw [e1, Real.sin_pi_div_two_sub, Real.cos_abs,
        show 2 * π / A * X / 2 = π * X / A by ring, show 2 * π / A / 2 = π / A by ring]

instance instFactReflectionConditions
    [Fact DepthParameterHypotheses] [Fact GluingDictionary] [Fact LateTimeIndependence] [Fact PunctureEstimatesHold] [Fact SmoothDiffeoFamilyClosure] [Fact TwoLogCosecantProfileProperties] :
    Fact ReflectionConditions := ⟨reflectionConditions⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
