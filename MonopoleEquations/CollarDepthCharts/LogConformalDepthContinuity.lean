import MonopoleEquations.CollarDepthCharts.LogConformalDepthMap
open scoped ContDiff Topology Real ComplexConjugate
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LogConformalDepthChart
open MonopoleEquations.BubbleGluing

theorem continuous_realFourSpaceToComplexPair : Continuous realFourSpaceToComplexPair := by
  have : realFourSpaceToComplexPair = fun x : RealFourSpace => (((x 0 : ℝ) : ℂ) + ((x 1 : ℝ) : ℂ) * Complex.I,
      ((x 2 : ℝ) : ℂ) + ((x 3 : ℝ) : ℂ) * Complex.I) := by
    funext x; simp [realFourSpaceToComplexPair, Complex.mk_eq_add_mul_I]
  rw [this]; fun_prop

theorem continuous_secondComplexCoord : Continuous secondComplexCoordinate := continuous_snd.comp continuous_realFourSpaceToComplexPair

theorem lt_logNorm_of_lt_scaledLogNorm (g : GluingData) (hL : 0 < g.depth) (w : ℂ) (a : ℝ) (h : a < g.scaledLogNorm w) : a * (g.depth / 1000) < logNorm w := by
  have h' : a < logNorm w / (g.depth / 1000) := h
  rwa [lt_div_iff₀ (by positivity)] at h'

theorem logNorm_lt_of_scaledLogNorm_lt (g : GluingData) (hL : 0 < g.depth) (w : ℂ) (a : ℝ) (h : g.scaledLogNorm w < a) : logNorm w < a * (g.depth / 1000) := by
  have h' : logNorm w / (g.depth / 1000) < a := h
  rwa [div_lt_iff₀ (by positivity)] at h'

theorem mem_sheetRegion [Fact MemMiddleDomainIffTubeCoords] (g : GluingData) (hg : g.IsAdmissible) (hL : 0 < g.depth) (j : ℤ) (z : ℂ) (p : ComplexTwoSpace)
    (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) (hM : g.normalizedTubeChart .horizontalDeck p ∈ g.middleDomain) (h2 : p.2 = Complex.exp (z - j * g.depth)) :
    z ∈ g.sheetRegion j := by
  obtain ⟨_, h⟩ := ((Fact.out : MemMiddleDomainIffTubeCoords) g hg .horizontalDeck p hp).mp hM
  have e0 := (h 0).1; have e1 := (h 1).1; have e2 := (h 2).1
  simp only [neighborLogRadius, GluingData.neighborOffset, h2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at e0 e1 e2
  have a0 := lt_logNorm_of_lt_scaledLogNorm g hL _ _ (show (-501 : ℝ) < g.scaledLogNorm (Complex.exp (z - j * g.depth)) by linarith)
  have a1 := logNorm_lt_of_scaledLogNorm_lt g hL _ _ (show g.scaledLogNorm (Complex.exp (z - j * g.depth)) < 501 by linarith)
  have a2 := lt_logNorm_of_lt_scaledLogNorm g hL _ _ (show (-1001 : ℝ) < g.scaledLogNorm (localCoordAtOne (Complex.exp (z - j * g.depth))) by linarith)
  rw [logNorm_exp] at a0 a1
  simp only [Complex.sub_re, Complex.mul_re, Complex.intCast_re, Complex.ofReal_re, Complex.intCast_im,
    Complex.ofReal_im, mul_zero, sub_zero] at a0 a1
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> linarith
  · linarith
  · rw [← h2]; exact hp.2.1

theorem mem_latticeDiskRegion [Fact MemMiddleDomainIffTubeCoords] (g : GluingData) (hg : g.IsAdmissible) (hL : 0 < g.depth) (j k : ℤ) (z : ℂ) (p : ComplexTwoSpace)
    (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) (hM : g.normalizedTubeChart .horizontalNeg p ∈ g.middleDomain) (hz : z ∈ g.cuspComplement) (hn : ‖z - g.torusLattice j k‖ < 1)
    (h2 : p.2 = g.normalizedBaseCoord (z - g.torusLattice j k)) : z ∈ g.latticeDiskRegion j k := by
  obtain ⟨_, h⟩ := ((Fact.out : MemMiddleDomainIffTubeCoords) g hg .horizontalNeg p hp).mp hM
  have e2 := (h 2).1
  simp only [neighborLogRadius, GluingData.neighborOffset, h2, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at e2
  have a2 := lt_logNorm_of_lt_scaledLogNorm g hL _ _ (show (-1001 : ℝ) < g.scaledLogNorm (localCoordAtOne (g.normalizedBaseCoord (z - g.torusLattice j k))) by linarith)
  refine ⟨hz, hn, by linarith, ?_⟩
  rw [← h2]; exact hp.2.1

theorem hasExtendedCoverCoords_horizontalDeck (g : GluingData) (j : ℤ) (y : RealFourSpace) (hp : faceTwoThreeTubePoint g j y ∈ g.normalizedTubeDomain .horizontalDeck)
    (hM : g.normalizedTubeChart .horizontalDeck (faceTwoThreeTubePoint g j y) ∈ g.middleDomain) : g.HasExtendedCoverCoords (expChart y) ((.middle, true), g.normalizedTubeChart .horizontalDeck (faceTwoThreeTubePoint g j y)) := by
  refine ⟨hM, Or.inl ⟨rfl, faceTwoThreeTubePoint g j y, hp, j, rfl, rfl, ?_⟩⟩
  simp only [faceTwoThreeTubePoint, expChart]
  rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

theorem hasExtendedCoverCoords_horizontalNeg (g : GluingData) (j k : ℤ) (y : RealFourSpace) (hp : faceOneThreeTubePoint g j k y ∈ g.normalizedTubeDomain .horizontalNeg)
    (hM : g.normalizedTubeChart .horizontalNeg (faceOneThreeTubePoint g j k y) ∈ g.middleDomain) (hn : ‖secondComplexCoordinate y - g.torusLattice j k‖ < 1) :
    g.HasExtendedCoverCoords (expChart y) ((.middle, false), g.normalizedTubeChart .horizontalNeg (faceOneThreeTubePoint g j k y)) := by
  refine ⟨hM, Or.inr ⟨rfl, faceOneThreeTubePoint g j k y, hp, j, k, rfl, hn, rfl, ?_⟩⟩
  simp [faceOneThreeTubePoint, expChart]

theorem exists_tubePoint_of_hasExtendedCoverCoords (g : GluingData) (x : RealFourSpace) (b : LabeledPiece × ComplexTwoSpace) (h : g.HasExtendedCoverCoords (expChart x) b) :
    (b.1 = (.middle, true) ∧ ∃ j : ℤ, faceTwoThreeTubePoint g j x ∈ g.normalizedTubeDomain .horizontalDeck ∧ g.normalizedTubeChart .horizontalDeck (faceTwoThreeTubePoint g j x) = b.2) ∨
    (b.1 = (.middle, false) ∧ ∃ j k : ℤ, faceOneThreeTubePoint g j k x ∈ g.normalizedTubeDomain .horizontalNeg ∧ g.normalizedTubeChart .horizontalNeg (faceOneThreeTubePoint g j k x) = b.2 ∧
      ‖secondComplexCoordinate x - g.torusLattice j k‖ < 1) := by
  rcases h.2 with ⟨h1, p, hp, j, ht, h2, h3⟩ | ⟨h1, p, hp, j, k, ht, hn, h2, h3⟩
  · left
    refine ⟨h1, j, ?_⟩
    have e : p = faceTwoThreeTubePoint g j x := by
      have e2 : p.2 = (faceTwoThreeTubePoint g j x).2 := h2
      refine Prod.ext ?_ e2
      have h3' : Complex.exp (realFourSpaceToComplexPair x).1 = p.1 * Complex.exp (π * g.twists.areaTwist (g.areaCoord (logNorm (Complex.exp (secondComplexCoordinate x - j * g.depth))))
          * Complex.I) := by rw [h2] at h3; exact h3
      simp only [faceTwoThreeTubePoint]
      rw [h3', mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    subst e; exact ⟨hp, ht⟩
  · right
    refine ⟨h1, j, k, ?_⟩
    have e : p = faceOneThreeTubePoint g j k x := by
      refine Prod.ext ?_ h2
      have : (expChart x).1 = Complex.exp (realFourSpaceToComplexPair x).1 := rfl
      simp only [faceOneThreeTubePoint]; rw [← this, h3, Complex.conj_conj]
    subst e; exact ⟨hp, ht, hn⟩

theorem eventually_mem_normalizedTubeDomain_middleDomain [Fact NormalizationPropertiesHold] [Fact MonopoleEquations.BubbleGluing.TubeStripPropertiesHold] [Fact MemMiddleDomainIffTubeCoords] (g : GluingData) (hg : g.IsAdmissible) (D : TubeFace) (p : RealFourSpace → ComplexTwoSpace)
    (x : RealFourSpace) (hc : ContinuousAt p x) (hp : p x ∈ g.normalizedTubeDomain D) (hM : g.normalizedTubeChart D (p x) ∈ g.middleDomain) :
    ∀ᶠ y in 𝓝 x, p y ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D (p y) ∈ g.middleDomain := by
  have hS : p x ∈ g.tubeStrip D (g.scaledLogNorm (p x).1 + 1) := by
    obtain ⟨h1, h2⟩ := ((Fact.out : MemMiddleDomainIffTubeCoords) g hg D (p x) hp).mp hM
    exact ⟨((Fact.out : NormalizationPropertiesHold) g hg).fst_ne_zero_of_mem_normalizedTubeDomain D _ hp, hp.1, hp.2.1, h1, by linarith, h2⟩
  have hU : g.normalizedTubeDomain D ∩ g.tubeStrip D (g.scaledLogNorm (p x).1 + 1) ∈ 𝓝 (p x) :=
    (((Fact.out : MonopoleEquations.BubbleGluing.TubeStripPropertiesHold) g hg).isOpen_normalizedTubeDomain D).inter (((Fact.out : MonopoleEquations.BubbleGluing.TubeStripPropertiesHold) g hg).isOpen_tubeStrip D _)
      |>.mem_nhds ⟨hp, hS⟩
  filter_upwards [hc.preimage_mem_nhds hU] with y ⟨hy1, hy2⟩
  refine ⟨hy1, ((Fact.out : MemMiddleDomainIffTubeCoords) g hg D (p y) hy1).mpr ⟨hy2.2.2.2.1, hy2.2.2.2.2.2⟩⟩

theorem continuousAt_faceTwoThreeTubePoint (g : GluingData) (j : ℤ) (x : RealFourSpace) : ContinuousAt (faceTwoThreeTubePoint g j) x := by
  have hb := g.twists.contDiff_areaTwist.continuous
  have hS := g.contDiff_areaCoord.continuous
  have h1 := continuous_realFourSpaceToComplexPair
  have h2 := continuous_secondComplexCoord
  have e : faceTwoThreeTubePoint g j = fun y => (Complex.exp (realFourSpaceToComplexPair y).1 *
      Complex.exp (-(π * g.twists.areaTwist (g.areaCoord (secondComplexCoordinate y - j * g.depth).re) * Complex.I)), Complex.exp (secondComplexCoordinate y - j * g.depth)) := by
    funext y; simp only [faceTwoThreeTubePoint, logNorm_exp]
  have h1' : Continuous fun y : RealFourSpace => Complex.exp (realFourSpaceToComplexPair y).1 :=
    Complex.continuous_exp.comp (continuous_fst.comp continuous_realFourSpaceToComplexPair)
  rw [e]; exact Continuous.continuousAt ((h1'.mul (by fun_prop)).prodMk (by fun_prop))

theorem exp_add_one_ne_zero (w : ℂ) (hw : ‖w‖ < 1) : Complex.exp w + 1 ≠ 0 := by
  intro h
  have e : Complex.exp (w - π * Complex.I) = 1 := by
    rw [Complex.exp_sub, Complex.exp_pi_mul_I, show Complex.exp w = -1 by linear_combination h]; norm_num
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp e
  have him := congrArg Complex.im hn
  simp at him
  have h1 : (1 : ℤ) ≤ |2 * n + 1| := by
    rcases le_or_gt 0 n with h | h
    · rw [abs_of_pos (by omega)]; omega
    · rw [abs_of_neg (by omega)]; omega
  have h1' : (1 : ℝ) ≤ |2 * (n : ℝ) + 1| := by exact_mod_cast h1
  have hi : w.im = π * (2 * n + 1) := by linarith
  have := Complex.abs_im_le_norm w
  rw [hi, abs_mul, abs_of_pos Real.pi_pos] at this
  nlinarith [Real.pi_gt_three]

theorem continuousAt_faceOneThreeTubePoint (g : GluingData) (j k : ℤ) (x : RealFourSpace) (hz : secondComplexCoordinate x ∈ g.cuspComplement) (hn : ‖secondComplexCoordinate x - g.torusLattice j k‖ < 1) :
    ContinuousAt (faceOneThreeTubePoint g j k) x := by
  have h1 := continuous_realFourSpaceToComplexPair
  have h2 := continuous_secondComplexCoord
  have hw1 := exp_add_one_ne_zero _ hn
  have hX : ContinuousAt (fun y => localCoordAtOne (Complex.exp (secondComplexCoordinate y - g.torusLattice j k))) x := by
    unfold localCoordAtOne; exact ContinuousAt.div (by fun_prop) (by fun_prop) hw1
  have hd : 2 * conj (localCoordAtOne (Complex.exp (secondComplexCoordinate x - g.torusLattice j k))) + (g.expNegDepth : ℂ) ^ 2 ≠ 0 := by
    intro h
    have h' := congrArg conj h
    simp only [map_add, map_mul, map_pow, Complex.conj_conj, Complex.conj_ofReal, map_ofNat, map_zero] at h'
    exact (hz j k hn).2.1 (by linear_combination h')
  have hB : ContinuousAt (fun y => g.horizontalNegBaseCoord (localCoordAtOne (Complex.exp (secondComplexCoordinate y - g.torusLattice j k)))) x := by
    unfold GluingData.horizontalNegBaseCoord; exact ContinuousAt.div (by fun_prop) (by fun_prop) hd
  have h1' : Continuous fun y : RealFourSpace => conj (Complex.exp (realFourSpaceToComplexPair y).1) :=
    Complex.continuous_conj.comp (Complex.continuous_exp.comp (continuous_fst.comp continuous_realFourSpaceToComplexPair))
  exact ContinuousAt.prodMk h1'.continuousAt hB

end MonopoleEquations.LogConformalDepthChart
