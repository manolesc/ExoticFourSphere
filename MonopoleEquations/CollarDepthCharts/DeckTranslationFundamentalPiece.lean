import MonopoleEquations.CollarDepthCharts.CollarChartSmoothness
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Metric Filter FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.DeckTranslationRelation
open MonopoleEquations.BubbleGluing

def prongFundamentalPiece (ρ : ℝ) : Set RealFourSpace :=
  {y | y 1 ∈ Icc 0 (2 * π) ∧ y 3 ∈ Icc 0 (2 * π) ∧ evenCoordsNorm y ≤ ρ ∧ -(TubeModelGeometry.invTubeRadius / 2) ≤ y 2}

lemma evenCoordsToComplex_eq (y : RealFourSpace) : TubeModelGeometry.evenCoordsToComplex y = (y 0 : ℂ) + (y 2 : ℂ) * I := by
  apply Complex.ext <;> simp [TubeModelGeometry.evenCoordsToComplex]

lemma continuous_evenCoordsNorm : Continuous evenCoordsNorm := by
  have : evenCoordsNorm = fun y : RealFourSpace => ‖(y 0 : ℂ) + (y 2 : ℂ) * I‖ := funext fun y => by rw [evenCoordsNorm, evenCoordsToComplex_eq]
  rw [this]
  exact ((continuous_ofReal.comp (coordProj 0).continuous).add
    ((continuous_ofReal.comp (coordProj 2).continuous).mul continuous_const)).norm

lemma abs_apply_zero_le_evenCoordsNorm (y : RealFourSpace) : |y 0| ≤ evenCoordsNorm y := Complex.abs_re_le_norm (TubeModelGeometry.evenCoordsToComplex y)
lemma abs_apply_two_le_evenCoordsNorm (y : RealFourSpace) : |y 2| ≤ evenCoordsNorm y := Complex.abs_im_le_norm (TubeModelGeometry.evenCoordsToComplex y)

lemma isCompact_prongFundamentalPiece (ρ : ℝ) : IsCompact (prongFundamentalPiece ρ) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact (isClosed_Icc.preimage (coordProj 1).continuous).inter ((isClosed_Icc.preimage (coordProj 3).continuous).inter
      ((isClosed_le continuous_evenCoordsNorm continuous_const).inter (isClosed_le continuous_const (coordProj 2).continuous)))
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨2 * (|ρ| + 8), fun y hy => ?_⟩
    simp only [prongFundamentalPiece, mem_ofPred_eq] at hy
    obtain ⟨h1, h3, hr, -⟩ := hy
    have hp := Real.pi_le_four
    have b0 : |y 0| ≤ |ρ| + 8 := by linarith [abs_apply_zero_le_evenCoordsNorm y, le_abs_self ρ]
    have b2 : |y 2| ≤ |ρ| + 8 := by linarith [abs_apply_two_le_evenCoordsNorm y, le_abs_self ρ]
    have b1 : |y 1| ≤ |ρ| + 8 := by rw [abs_of_nonneg h1.1]; linarith [h1.2, abs_nonneg ρ]
    have b3 : |y 3| ≤ |ρ| + 8 := by rw [abs_of_nonneg h3.1]; linarith [h3.2, abs_nonneg ρ]
    have sq : ∀ a : ℝ, |a| ≤ |ρ| + 8 → a ^ 2 ≤ (|ρ| + 8) ^ 2 := fun a h =>
      sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
    have hsq : ‖y‖ ^ 2 ≤ (2 * (|ρ| + 8)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq _ b0, sq _ b1, sq _ b2, sq _ b3]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

variable {g : GluingData} (X : ExtendedCollar g)

lemma eq_of_isFoldRelated_of_isFoldRelated {x w1 w2 : RealFourSpace} (h1 : IsFoldRelated g x w1) (h2 : IsFoldRelated g x w2) : w1 = w2 :=
  realFourSpaceToComplexPair_injective (Prod.ext (h1.1.trans h2.1.symm) (isReflection_unique h1.2 h2.2))

lemma apply_zero_eq_of_isDeckRelated {x x' : RealFourSpace} (h : IsDeckRelated g x x') : x' 0 = x 0 := by
  obtain ⟨j, k, m, h1, -⟩ := isDeckRelated_iff.1 h
  have := congrArg Complex.re h1; simpa [realFourSpaceToComplexPair] using this

lemma collarChart_apply_zero (y : RealFourSpace) : X.collarChart y 0 = X.heightFunction (y 2) := by simp [ExtendedCollar.collarChart, complexPairToRealFourSpace]

lemma evenCoordsNorm_negPlaneInvolution (y : RealFourSpace) : evenCoordsNorm (TubeModelGeometry.negPlaneInvolution y) = evenCoordsNorm y := by
  have : TubeModelGeometry.evenCoordsToComplex (TubeModelGeometry.negPlaneInvolution y) = -TubeModelGeometry.evenCoordsToComplex y := by apply Complex.ext <;> simp [TubeModelGeometry.evenCoordsToComplex, TubeModelGeometry.negPlaneInvolution]
  rw [evenCoordsNorm, evenCoordsNorm, this, norm_neg]

lemma evenCoordsNorm_angleShift (a b : ℝ) (y : RealFourSpace) : evenCoordsNorm (TubeModelGeometry.angleShift a b y) = evenCoordsNorm y := by
  have : TubeModelGeometry.evenCoordsToComplex (TubeModelGeometry.angleShift a b y) = TubeModelGeometry.evenCoordsToComplex y := by apply Complex.ext <;> simp [TubeModelGeometry.evenCoordsToComplex, TubeModelGeometry.angleShift]
  rw [evenCoordsNorm, evenCoordsNorm, this]

lemma exists_mem_prongFundamentalPiece_isDeckRelated (hHm : StrictMono X.heightFunction) {ρ : ℝ} {x' : RealFourSpace} (h0 : X.heightFunction (-(TubeModelGeometry.invTubeRadius / 2)) < x' 0) {y : RealFourSpace}
    (hy : y ∈ prongChartDomain) (hr : evenCoordsNorm y ≤ ρ) (h : IsDeckOrFoldRelated g (X.collarChart y) x') : ∃ z ∈ prongFundamentalPiece ρ, IsDeckRelated g (X.collarChart z) x' := by
  have hy0 : |y 0| < 11 := by linarith [hy.1]
  have key : ∃ w : RealFourSpace, evenCoordsNorm w = evenCoordsNorm y ∧ |w 0| < 11 ∧ IsDeckRelated g (X.collarChart w) x' := by
    rcases isDeckOrFoldRelated_iff.1 h with h | h
    · exact ⟨y, rfl, hy0, h⟩
    · obtain ⟨w, hf, hd⟩ := exists_isFoldRelated_isDeckRelated_iff.2 h
      refine ⟨TubeModelGeometry.negPlaneInvolution y, evenCoordsNorm_negPlaneInvolution y, by simpa [TubeModelGeometry.negPlaneInvolution] using hy0, ?_⟩
      rwa [eq_of_isFoldRelated_of_isFoldRelated (isFoldRelated_collarChart_negPlaneInvolution X hy0) hf]
  obtain ⟨w, hwr, hw0, hwd⟩ := key
  set a : ℤ := ⌊w 1 / (2 * π)⌋ with ha
  set b : ℤ := ⌊w 3 / (2 * π)⌋ with hb
  set z := TubeModelGeometry.angleShift (-(a * (2 * π))) (-(b * (2 * π))) w with hz
  have hzw : TubeModelGeometry.angleShift (a * (2 * π)) (b * (2 * π)) z = w := by
    ext i; fin_cases i <;> simp [hz, TubeModelGeometry.angleShift]
  have hz0 : |z 0| < 11 := by simpa [hz, TubeModelGeometry.angleShift] using hw0
  have hd : IsDeckRelated g (X.collarChart z) x' := by
    have := isDeckRelated_collarChart_angleShift X hz0 a b; rw [hzw] at this; exact isDeckRelated_trans this hwd
  have hp : 0 < 2 * π := by positivity
  have f1 := Int.floor_le (w 1 / (2 * π))
  have f1' := Int.lt_floor_add_one (w 1 / (2 * π))
  have f3 := Int.floor_le (w 3 / (2 * π))
  have f3' := Int.lt_floor_add_one (w 3 / (2 * π))
  rw [← ha, le_div_iff₀ hp] at f1
  rw [← ha, div_lt_iff₀ hp] at f1'
  rw [← hb, le_div_iff₀ hp] at f3
  rw [← hb, div_lt_iff₀ hp] at f3'
  have z1 : z 1 = w 1 - a * (2 * π) := by simp [hz, TubeModelGeometry.angleShift]; ring
  have z3 : z 3 = w 3 - b * (2 * π) := by simp [hz, TubeModelGeometry.angleShift]; ring
  refine ⟨z, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, hd⟩
  · rw [z1]; linarith
  · rw [z1]; nlinarith
  · rw [z3]; linarith
  · rw [z3]; nlinarith
  · rw [hz, evenCoordsNorm_angleShift, hwr]; exact hr
  · have := apply_zero_eq_of_isDeckRelated hd; rw [collarChart_apply_zero] at this; rw [this] at h0
    exact (hHm.lt_iff_lt.1 h0).le

variable (g) in
def deckTranslation (t : ℤ × ℤ × ℤ) : RealFourSpace := complexPairToRealFourSpace (t.1 * (2 * π * I), g.torusLattice t.2.1 t.2.2)

lemma realFourSpaceToComplexPair_add_complexPairToRealFourSpace (x : RealFourSpace) (p : ℂ × ℂ) : realFourSpaceToComplexPair (x + complexPairToRealFourSpace p) = realFourSpaceToComplexPair x + p := by
  simp only [realFourSpaceToComplexPair, complexPairToRealFourSpace]; ext <;> apply Complex.ext <;> simp

lemma isDeckRelated_iff_exists_deckTranslation {x x' : RealFourSpace} : IsDeckRelated g x x' ↔ ∃ t, x' = x + deckTranslation g t := by
  rw [isDeckRelated_iff]; constructor
  · rintro ⟨j, k, m, h1, h2⟩
    exact ⟨(m, j, k), realFourSpaceToComplexPair_injective (by rw [deckTranslation, realFourSpaceToComplexPair_add_complexPairToRealFourSpace]; exact Prod.ext h1 h2)⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t.2.1, t.2.2, t.1, by rw [deckTranslation, realFourSpaceToComplexPair_add_complexPairToRealFourSpace]; rfl, by rw [deckTranslation, realFourSpaceToComplexPair_add_complexPairToRealFourSpace]; rfl⟩

lemma deckTranslation_apply_one (t : ℤ × ℤ × ℤ) : deckTranslation g t 1 = t.1 * (2 * π) := by simp [deckTranslation, complexPairToRealFourSpace]
lemma deckTranslation_apply_two (t : ℤ × ℤ × ℤ) : deckTranslation g t 2 = t.2.1 * g.depth := by simp [deckTranslation, complexPairToRealFourSpace, GluingData.torusLattice]
lemma deckTranslation_apply_three (t : ℤ × ℤ × ℤ) : deckTranslation g t 3 = t.2.2 * (2 * π) := by simp [deckTranslation, complexPairToRealFourSpace, GluingData.torusLattice]

lemma mem_Icc_of_norm_mul_le {m : ℤ} {c R : ℝ} {N : ℤ} (hc : 1 ≤ c) (h : ‖(m : ℝ) * c‖ ≤ R) (hN : R ≤ N) :
    m ∈ Icc (-N) N := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < c)] at h
  have h1 : |(m : ℝ)| ≤ N := by nlinarith [abs_nonneg (m : ℝ)]
  rw [abs_le] at h1
  exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩

theorem eventually_forall_related_lt_evenCoordsNorm (hH : ContDiff ℝ ∞ X.heightFunction) (hHm : StrictMono X.heightFunction) (hL : 1 ≤ g.depth) {ρ : ℝ} (hρ : ρ ≤ 9)
    {x : RealFourSpace} (hx0 : X.heightFunction (-(TubeModelGeometry.invTubeRadius / 2)) < x 0) (hx : ∀ y ∈ prongChartDomain, IsDeckOrFoldRelated g (X.collarChart y) x → ρ < evenCoordsNorm y) :
    ∀ᶠ x' in 𝓝 x, ∀ y ∈ prongChartDomain, IsDeckOrFoldRelated g (X.collarChart y) x' → ρ < evenCoordsNorm y := by
  have hK := isCompact_prongFundamentalPiece ρ
  have hKsm : ∀ y ∈ prongFundamentalPiece ρ, |y 0| < 11 := fun y hy => by have := abs_apply_zero_le_evenCoordsNorm y; linarith [hy.2.2.1]
  have hS : IsCompact (X.collarChart '' prongFundamentalPiece ρ) := hK.image_of_continuousOn fun y hy =>
    (contDiffAt_collarChart X hH (hKsm y hy)).continuousAt.continuousWithinAt
  obtain ⟨R0, hR0⟩ := hS.isBounded.exists_norm_le
  set N : ℤ := ⌈R0 + ‖x‖ + 1⌉ with hNdef
  set T : Set (ℤ × ℤ × ℤ) := Icc (-N) N ×ˢ Icc (-N) N ×ˢ Icc (-N) N with hT
  have hTf : T.Finite := (finite_Icc _ _).prod ((finite_Icc _ _).prod (finite_Icc _ _))
  set C := (fun p : RealFourSpace × (ℤ × ℤ × ℤ) => p.1 + deckTranslation g p.2) '' ((X.collarChart '' prongFundamentalPiece ρ) ×ˢ T) with hCdef
  have hC : IsCompact C := (hS.prod hTf.isCompact).image
    (continuous_fst.add ((continuous_of_discreteTopology (f := deckTranslation g)).comp continuous_snd))
  have hxC : x ∉ C := by
    rintro ⟨⟨s, t⟩, ⟨⟨z, hz, rfl⟩, -⟩, hxe⟩
    have hd : IsDeckRelated g (X.collarChart z) x := isDeckRelated_iff_exists_deckTranslation.2 ⟨t, hxe.symm⟩
    have h2 : -(TubeModelGeometry.invTubeRadius / 2) < z 2 := by
      rw [apply_zero_eq_of_isDeckRelated hd, collarChart_apply_zero] at hx0; exact hHm.lt_iff_lt.1 hx0
    have hzT : z ∈ prongChartDomain := ⟨by linarith [abs_apply_zero_le_evenCoordsNorm z, hz.2.2.1], h2,
      by linarith [le_abs_self (z 2), abs_apply_two_le_evenCoordsNorm z, hz.2.2.1]⟩
    exact absurd hz.2.2.1 (not_le.2 (hx z hzT (Or.inl hd)))
  have hev : ∀ᶠ x' in 𝓝 x, X.heightFunction (-(TubeModelGeometry.invTubeRadius / 2)) < x' 0 :=
    continuousAt_const.eventually_lt (coordProj 0).continuous.continuousAt hx0
  filter_upwards [ball_mem_nhds x one_pos, hC.isClosed.compl_mem_nhds hxC, hev] with x' hb hc h0
  intro y hy h
  by_contra hr; rw [not_lt] at hr
  obtain ⟨z, hz, hd⟩ := exists_mem_prongFundamentalPiece_isDeckRelated X hHm h0 hy hr h
  obtain ⟨t, ht⟩ := isDeckRelated_iff_exists_deckTranslation.1 hd
  apply hc
  have hs := hR0 _ ⟨z, hz, rfl⟩
  have hx' : ‖x'‖ ≤ ‖x‖ + 1 := by
    have := norm_sub_norm_le x' x; rw [mem_ball, dist_eq_norm] at hb; linarith
  have hdv : ‖deckTranslation g t‖ ≤ R0 + ‖x‖ + 1 := by
    have : deckTranslation g t = x' - X.collarChart z := by rw [ht]; abel
    rw [this]; linarith [norm_sub_le x' (X.collarChart z)]
  have hN : R0 + ‖x‖ + 1 ≤ N := Int.le_ceil _
  have c1 := PiLp.norm_apply_le (deckTranslation g t) 1
  have c2 := PiLp.norm_apply_le (deckTranslation g t) 2
  have c3 := PiLp.norm_apply_le (deckTranslation g t) 3
  rw [deckTranslation_apply_one] at c1; rw [deckTranslation_apply_two] at c2; rw [deckTranslation_apply_three] at c3
  have h2p : 1 ≤ 2 * π := by linarith [Real.pi_gt_three]
  refine ⟨(X.collarChart z, t), ⟨⟨z, hz, rfl⟩, ?_⟩, ht.symm⟩
  exact ⟨mem_Icc_of_norm_mul_le h2p (c1.trans hdv) hN, mem_Icc_of_norm_mul_le hL (c2.trans hdv) hN, mem_Icc_of_norm_mul_le h2p (c3.trans hdv) hN⟩

end MonopoleEquations.DeckTranslationRelation
