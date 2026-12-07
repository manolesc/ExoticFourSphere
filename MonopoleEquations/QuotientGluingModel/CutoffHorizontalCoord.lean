import MonopoleEquations.QuotientGluingModel.HorizontalDeckAndFacePoints
open scoped ComplexConjugate Real Topology
open Set Complex FourManifoldQuotient Metric
noncomputable section
namespace MonopoleEquations.BubbleCollarCurves
open MonopoleEquations.BubbleGluing

section
variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

theorem closedPieceMap_eq_pieceMap_of_mem_middleDomain (M : QuotientModel g C X) {u : ComplexTwoSpace} (hu : u ∈ g.middleDomain) : M.closedPieceMap u = M.pieceMap (.middle, true) u := by
  unfold QuotientModel.closedPieceMap; rw [if_pos hu]

theorem closedPieceMap_eq_tube_halfI_of_hasCoverCoords [Fact CoverCoordsPropertiesHold] (hg : g.IsAdmissible) (M : QuotientModel g C X) {θ : ℝ} {u : ComplexTwoSpace}
    (hZ : g.HasCoverCoords (C.coverCoords 1 θ halfI) ((.middle, true), u)) :
    u ∈ g.middleDomain ∧ M.closedPieceMap u = M.tubularInvolution.tube ((1, Circle.exp θ), halfI) := by
  have hmem := ((Fact.out : CoverCoordsPropertiesHold) g hg).mem_middleDomain _ _ hZ
  refine ⟨hmem.1, ?_⟩
  rw [closedPieceMap_eq_pieceMap_of_mem_middleDomain M hmem.1, M.tube_eq_pieceMap 1 θ halfI _ (by rw [norm_halfI]; norm_num) hZ]

theorem closedPieceMap_eq_tube_neg_halfI_of_hasCoverCoords [Fact CoverCoordsPropertiesHold] (hg : g.IsAdmissible) (M : QuotientModel g C X) {θ : ℝ} {u : ComplexTwoSpace}
    (hZ : g.HasCoverCoords (C.coverCoords 1 θ halfI) ((.middle, false), u)) :
    u ∈ g.middleDomain ∧ M.closedPieceMap u = M.tubularInvolution.tube ((1, Circle.exp θ), -halfI) := by
  have hmem := ((Fact.out : CoverCoordsPropertiesHold) g hg).mem_middleDomain _ _ hZ
  refine ⟨hmem.1, ?_⟩
  have h := M.tube_eq_pieceMap 1 θ halfI _ (by rw [norm_halfI]; norm_num) hZ
  have ht : M.tubularInvolution.involution (M.pieceMap (.middle, true) u) = M.pieceMap (.middle, false) u := M.involution_pieceMap (.middle, true) u hmem.1
  have hτ := M.tubularInvolution.involution_tube_eq_tube_neg (1, Circle.exp θ) halfI (by rw [norm_halfI]; norm_num)
  rw [closedPieceMap_eq_pieceMap_of_mem_middleDomain M hmem.1, ← hτ, h, ← ht, M.tubularInvolution.involution_involution]

theorem mem_offFixedPiece_of_closedPieceMap_eq_tube (M : QuotientModel g C X) {u : ComplexTwoSpace} (hu : u ∈ g.setOfLogRadiusGe 0) {T : CircleProdCircle} {ζ : ℂ} (hζ : ζ ≠ 0)
    (hn : ‖ζ‖ < 1) (hm : M.closedPieceMap u = M.tubularInvolution.tube (T, ζ)) : u ∈ M.offFixedPiece := by
  refine ⟨hu, fun h => ?_⟩
  rw [hm, M.tubularInvolution.involution_tube_eq_tube_neg T ζ hn] at h
  have hn' : ‖-ζ‖ < 1 := by rwa [norm_neg]
  have := M.tubularInvolution.tube_injOn (by simp [hn] : (T, -ζ) ∈ (univ : Set CircleProdCircle) ×ˢ ball (0 : ℂ) 1)
    (by simp [hn] : (T, ζ) ∈ (univ : Set CircleProdCircle) ×ˢ ball (0 : ℂ) 1) h
  have h2 : -ζ = ζ := congrArg Prod.snd this
  exact hζ (by linear_combination -h2 / 2)

theorem mem_setOfLogRadiusGe_zero_of_mem_middlePiece {u : ComplexTwoSpace} (hu : u ∈ g.middlePieceAwayFromCorners) : u ∈ g.setOfLogRadiusGe 0 := hu.1
end

section
variable (g : GluingData)

def cutoffHorizontalCoord (P : ComplexTwoSpace) : ℂ := 1 - (g.params.cutoffNearOne P.2 : ℂ) * horizontalZCoord g.params P / 2

theorem normalizedTubeChart_horizontalDeck_fst (p : ComplexTwoSpace) : (g.normalizedTubeChart .horizontalDeck p).1 = p.2 * cutoffHorizontalCoord g (g.fromNormalized .horizontalDeck p) := rfl

theorem normalizedTubeChart_horizontalNeg_fst (p : ComplexTwoSpace) (hp : ‖p.2‖ = 1) : (g.normalizedTubeChart .horizontalNeg p).1 = -(p.2 * cutoffHorizontalCoord g (g.fromNormalized .horizontalNeg p))⁻¹ := by
  have e : (g.fromNormalized .horizontalNeg p).2 = p.2 := by
    show p.2 * exp (-((g.twists.radialTwist (logNorm p.2) : ℝ) : ℂ) * I) = p.2
    have : logNorm p.2 = 0 := by unfold logNorm; rw [hp, Real.log_one]
    rw [this, g.twists.radialTwist_eq_zero 0 (by norm_num)]; simp
  show (-((g.fromNormalized .horizontalNeg p).2 * cutoffHorizontalCoord g (g.fromNormalized .horizontalNeg p)))⁻¹ = _
  rw [e, neg_inv]

theorem norm_cutoffOneSub_le (B : BasicCutoffProperties) (w : ℂ) : ‖cutoffOneSub w‖ ≤ 1 + ‖w‖ := by
  have ha := B.smoothCutoff_mem_unitInterval (16 / normSq w)
  have hb := B.smoothCutoff_mem_unitInterval (16 * normSq w)
  unfold cutoffOneSub
  calc _ ≤ ‖((1 - smoothCutoff (16 / normSq w) : ℝ) : ℂ)‖ + ‖((1 - smoothCutoff (16 * normSq w) : ℝ) : ℂ) * w‖ :=
        norm_sub_le _ _
    _ ≤ 1 + 1 * ‖w‖ := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg (by linarith)]
        exact add_le_add (by linarith) (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    _ = _ := by ring

theorem norm_horizontalCoefficient_le (B : BasicCutoffProperties) (k : Parameters) (w : ℂ) : ‖horizontalCoefficient k w‖ ≤ 1 + 2 * ‖w‖ := by
  have hχ' : 0 ≤ k.cutoffNearOne w ∧ k.cutoffNearOne w ≤ 1 := B.smoothCutoff_mem_unitInterval (normSq (w - 1) / k.cutoffRadius ^ 2)
  have e : horizontalCoefficient k w = ((1 - k.cutoffNearOne w : ℝ) : ℂ) * cutoffOneSub w + (k.cutoffNearOne w : ℂ) * (1 - 2 * w) := by
    simp only [horizontalCoefficient]; push_cast; ring
  have h12 : ‖(1 : ℂ) - 2 * w‖ ≤ 1 + 2 * ‖w‖ := by
    have := norm_sub_le (1 : ℂ) (2 * w)
    rw [norm_mul] at this; simpa using this
  have hp := norm_cutoffOneSub_le B w
  rw [e]
  calc _ ≤ ‖((1 - k.cutoffNearOne w : ℝ) : ℂ) * cutoffOneSub w‖ + ‖(k.cutoffNearOne w : ℂ) * (1 - 2 * w)‖ := norm_add_le _ _
    _ ≤ (1 - k.cutoffNearOne w) * (1 + ‖w‖) + k.cutoffNearOne w * (1 + 2 * ‖w‖) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hχ'.1]
        exact add_le_add (mul_le_mul_of_nonneg_left hp (by linarith))
          (mul_le_mul_of_nonneg_left h12 hχ'.1)
    _ ≤ _ := by nlinarith [norm_nonneg w]

theorem cutoffHorizontalCoord_re_pos [Fact BasicCutoffProperties] (hP : g.CutoffProfileProperties) {P : ComplexTwoSpace} (hd : P ∈ horizontalTubeDomain g.params) : 0 < (cutoffHorizontalCoord g P).re := by
  have B := (Fact.out : BasicCutoffProperties)
  obtain ⟨_, hlt, _, _⟩ := hd
  have hdl := hP.tubeRadius_bounds
  have hdel : tubeRadius g.params < 1 / 100 := by
    have : g.params.cutoffRadius ^ 4 < 1 := by
      have := hdl.2.2.1; have := hdl.2.1
      calc g.params.cutoffRadius ^ 4 < 1 ^ 4 := by gcongr; linarith
        _ = 1 := by norm_num
    linarith [hdl.1]
  have hm1 : 1 ≤ max 1 ‖P.2‖ := le_max_left _ _
  have hm2 : ‖P.2‖ ≤ max 1 ‖P.2‖ := le_max_right _ _
  have hn1 := norm_nonneg P.1
  have hn2 := norm_nonneg P.2
  have a1 : ‖P.1‖ < 1 / 100 := by nlinarith
  have a2 : ‖P.1‖ * ‖P.2‖ < 1 / 100 := by nlinarith
  have hB := norm_horizontalCoefficient_le B g.params P.2
  have a3 : ‖P.1 * horizontalCoefficient g.params P.2‖ ≤ 3 / 100 := by
    rw [norm_mul]; nlinarith [norm_nonneg (horizontalCoefficient g.params P.2)]
  have a4 : 1 ≤ ‖2 - P.1 * horizontalCoefficient g.params P.2‖ := by
    have := norm_sub_norm_le (2 : ℂ) (P.1 * horizontalCoefficient g.params P.2)
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith
  have a5 : ‖horizontalZCoord g.params P‖ ≤ 4 / 100 := by
    unfold horizontalZCoord
    rw [norm_div, div_le_iff₀ (by linarith)]
    have : ‖4 * P.2 * P.1‖ = 4 * (‖P.1‖ * ‖P.2‖) := by
      rw [norm_mul, norm_mul]; norm_num; ring
    rw [this]; nlinarith
  have hχ : 0 ≤ g.params.cutoffNearOne P.2 ∧ g.params.cutoffNearOne P.2 ≤ 1 := B.smoothCutoff_mem_unitInterval _
  have a6 : ‖(g.params.cutoffNearOne P.2 : ℂ) * horizontalZCoord g.params P / 2‖ ≤ 2 / 100 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hχ.1]
    have : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [this]; nlinarith [norm_nonneg (horizontalZCoord g.params P)]
  unfold cutoffHorizontalCoord
  rw [sub_re, one_re]
  have := Complex.re_le_norm ((g.params.cutoffNearOne P.2 : ℂ) * horizontalZCoord g.params P / 2)
  linarith
end

end MonopoleEquations.BubbleCollarCurves
