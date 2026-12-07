import MonopoleEquations.QuotientGluingModel.HorizontalMidRegionBounds
open scoped ComplexConjugate Real Topology
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.HorizontalMidRegion
open MonopoleEquations.BubbleGluing

theorem continuousAt_unitVector {z : ℂ} (hz : z ≠ 0) : ContinuousAt unitVector z := by
  unfold unitVector
  exact continuousAt_id.div (continuous_ofReal.comp continuous_norm).continuousAt
    (by exact_mod_cast norm_ne_zero_iff.2 hz)

theorem continuousAt_normalizedTubeCoord {x : ℂ} (ϑ : Circle) (hx : x ≠ 0) :
    ContinuousAt (fun q : ℂ × Circle => normalizedTubeCoord q.1 q.2) (x, ϑ) := by
  unfold normalizedTubeCoord
  have h1 : ContinuousAt (fun q : ℂ × Circle => ((q.2 : Circle) : ℂ)) (x, ϑ) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt
  have h2 : ContinuousAt (fun q : ℂ × Circle => unitVector q.1) (x, ϑ) :=
    (continuousAt_unitVector hx).comp_of_eq continuousAt_fst rfl
  exact h1.mul (Complex.continuous_conj.continuousAt.comp h2)

variable [Fact BasicCutoffProperties]

theorem continuousAt_horizontalCoefficient (k : Parameters) {w : ℂ} (hw : w ≠ 0) : ContinuousAt (horizontalCoefficient k) w := by
  have B := (Fact.out : BasicCutoffProperties)
  have hc : Continuous fun w : ℂ => (k.cutoffNearOne w : ℂ) :=
    continuous_ofReal.comp (B.contDiff_cutoffNearOne k).continuous
  have hp : ContinuousAt cutoffOneSub w := (B.contDiffAt_cutoffOneSub_of_ne_zero w hw).continuousAt
  unfold horizontalCoefficient
  exact ((continuousAt_const.sub hc.continuousAt).mul hp).add
    (hc.continuousAt.mul (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)))

theorem continuousAt_horizontalZCoord_comp (k : Parameters) {ν w : ℂ × Circle → ℂ} {q : ℂ × Circle} (hν : ContinuousAt ν q)
    (hw : ContinuousAt w q) (hw0 : w q ≠ 0) (hd : 2 - ν q * horizontalCoefficient k (w q) ≠ 0) :
    ContinuousAt (fun q => horizontalZCoord k (ν q, w q)) q := by
  unfold horizontalZCoord
  exact ((continuousAt_const.mul hw).mul hν).div
    (continuousAt_const.sub (hν.mul ((continuousAt_horizontalCoefficient k hw0).comp_of_eq hw rfl))) hd

theorem two_sub_mul_horizontalCoefficient_ne_zero (k : Parameters) {ν w : ℂ} {q : ℝ} (hν : ‖ν‖ ≤ q) (hq : q ≤ 1 / 1000) (hw : ‖w‖ ≤ 4) :
    2 - ν * horizontalCoefficient k w ≠ 0 := by
  intro h; have := one_le_norm_two_sub_mul_horizontalCoefficient k hν hq hw; rw [h, norm_zero] at this; norm_num at this

variable {g : GluingData}

theorem continuousOn_tubeZCoord (hg : g.IsAdmissible) : ContinuousOn (tubeZCoord g) (midAnnularRegion ×ˢ univ) := by
  rintro ⟨x, ϑ⟩ hq
  obtain ⟨hx0, -, -, hx4, -⟩ := norm_bounds_of_mem_midAnnularRegion hq.1
  obtain ⟨-, -, hq0, hq1, -⟩ := bounds_of_isAdmissible hg
  apply ContinuousAt.continuousWithinAt
  have hν : ‖normalizedTubeCoord x ϑ * (g.expNegDepth : ℂ)‖ ≤ g.expNegDepth := by
    rw [norm_mul, norm_normalizedTubeCoord hx0, Complex.norm_real, Real.norm_of_nonneg hq0.le, one_mul]
  exact continuousAt_horizontalZCoord_comp g.params (ν := fun q => normalizedTubeCoord q.1 q.2 * (g.expNegDepth : ℂ)) (w := fun q => q.1)
    ((continuousAt_normalizedTubeCoord ϑ hx0).mul continuousAt_const) continuousAt_fst hx0 (two_sub_mul_horizontalCoefficient_ne_zero g.params hν hq1 hx4)

theorem continuousOn_reflectedTubeZCoord (hg : g.IsAdmissible) : ContinuousOn (reflectedTubeZCoord g) (midAnnularRegion ×ˢ univ) := by
  rintro ⟨x, ϑ⟩ hq
  obtain ⟨hx0, -, -, hx4, -⟩ := norm_bounds_of_mem_midAnnularRegion hq.1
  obtain ⟨-, -, hq0, hq1, -⟩ := bounds_of_isAdmissible hg
  apply ContinuousAt.continuousWithinAt
  have hcx : conj x ≠ 0 := (map_ne_zero _).2 hx0
  have hN0 : conj (normalizedTubeCoord x ϑ) ≠ 0 := by
    rw [map_ne_zero]; intro h; have := norm_normalizedTubeCoord hx0 ϑ; rw [h, norm_zero] at this; norm_num at this
  have hν : ‖-(conj (normalizedTubeCoord x ϑ))⁻¹ * (g.expNegDepth : ℂ)‖ ≤ g.expNegDepth := by
    rw [inv_conj_eq_self_of_norm_eq_one (norm_normalizedTubeCoord hx0 ϑ), norm_mul, norm_neg, norm_normalizedTubeCoord hx0, Complex.norm_real,
      Real.norm_of_nonneg hq0.le, one_mul]
  have hx4' : ‖conj x‖ ≤ 4 := by rwa [Complex.norm_conj]
  have hw : ContinuousAt (fun q : ℂ × Circle => conj q.1) (x, ϑ) :=
    Complex.continuous_conj.continuousAt.comp continuousAt_fst
  have hνc : ContinuousAt (fun q : ℂ × Circle => -(conj (normalizedTubeCoord q.1 q.2))⁻¹ * (g.expNegDepth : ℂ)) (x, ϑ) :=
    (((Complex.continuous_conj.continuousAt.comp (continuousAt_normalizedTubeCoord ϑ hx0)).inv₀ hN0).neg).mul
      continuousAt_const
  exact (continuousAt_horizontalZCoord_comp g.params hνc hw hcx (two_sub_mul_horizontalCoefficient_ne_zero g.params hν hq1 hx4')).div hw hcx

omit [Fact BasicCutoffProperties] in
theorem cutLevel_lt_neighborOffset_of_mem_midAnnularRegion (hg : g.IsAdmissible) {x : ℂ} (hx : x ∈ midAnnularRegion) : ∀ j, cutLevel .horizontal j < g.neighborOffset .horizontal j x := by
  obtain ⟨-, -, -, -, hr0⟩ := bounds_of_isAdmissible hg
  obtain ⟨hx0, hx1, h1, h2, h3, h4⟩ := norm_bounds_of_mem_midAnnularRegion hx
  have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hlx1 : logNorm x ≤ 3 := by
    have := Real.log_le_sub_one_of_pos hxp; simp only [logNorm]; linarith
  have hlx2 : -3 ≤ logNorm x := by
    have h := Real.one_sub_inv_le_log_of_pos hxp
    have : ‖x‖⁻¹ ≤ 4 := by rw [inv_le_comm₀ hxp (by norm_num)]; linarith
    simp only [logNorm]; linarith
  have hXn : ‖localCoordAtOne x‖ = 2 * ‖x - 1‖ / ‖x + 1‖ := by simp [localCoordAtOne]
  have hx1' : ‖x + 1‖ ≤ 5 := by have := norm_add_le x 1; simp at this; linarith
  have hXp : 1 / 5 ≤ ‖localCoordAtOne x‖ := by
    rw [hXn, le_div_iff₀ (by linarith)]; linarith
  have hXX : -4 ≤ logNorm (localCoordAtOne x) := by
    have h := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < ‖localCoordAtOne x‖)
    have : ‖localCoordAtOne x‖⁻¹ ≤ 5 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    simp only [logNorm]; linarith
  have hr : 0 < g.heightUnit := by linarith
  have a1 : g.scaledLogNorm x < 35 := by rw [GluingData.scaledLogNorm, div_lt_iff₀ hr]; nlinarith
  have a2 : -500 < g.scaledLogNorm x := by rw [GluingData.scaledLogNorm, lt_div_iff₀ hr]; nlinarith
  have a3 : -2000 < g.scaledLogNorm (localCoordAtOne x) := by rw [GluingData.scaledLogNorm, lt_div_iff₀ hr]; nlinarith
  intro j
  fin_cases j <;> simp [cutLevel, GluingData.neighborOffset] <;> linarith

omit [Fact BasicCutoffProperties] in
theorem truncLogRadius_pos [Fact BubbleGluing.TubeStripPropertiesHold] [Fact BubbleGluing.NeighborPropertiesHold] (hg : g.IsAdmissible) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontal)
    (hlr : g.scaledLogNorm p.1 = 0) (hlo : ∀ j, cutLevel .horizontal j < g.neighborOffset .horizontal j p.2) (D' : TubeFace)
    (hD' : D' = .horizontalNeg ∨ D' = .horizontalDeck) : 0 < g.truncLogRadius D' 1 (g.normalizedTubeChart .horizontal p) := by
  have S := (Fact.out : BubbleGluing.TubeStripPropertiesHold) g hg
  have Nb := (Fact.out : BubbleGluing.NeighborPropertiesHold) g hg
  by_cases hu : g.normalizedTubeChart .horizontal p ∈ tube g.params D'
  · rw [← S.image_normalizedTubeChart D'] at hu
    obtain ⟨p', hp', hpu⟩ := hu
    rw [← hpu, S.truncLogRadius_normalizedTubeChart D' 1 p' hp']
    have hne : TubeFace.horizontal ≠ D' := by rcases hD' with rfl | rfl <;> decide
    obtain ⟨j, hj, hlg, -⟩ := Nb.neighbor_of_normalizedTubeChart_eq .horizontal D' hne p hp p' hp' hpu.symm
    rcases hD' with rfl | rfl
    · fin_cases j <;> simp [neighbor] at hj
    · fin_cases j <;> simp [neighbor] at hj
      have := hlo 2
      simp only [cutLevel] at this
      rw [lt_min_iff]; refine ⟨?_, one_pos⟩
      rw [hlg, hlr]; simp [neighborLogRadius]
      simpa using this
  · rw [S.truncLogRadius_of_not_mem_tube D' 1 _ hu]; exact one_pos

end MonopoleEquations.HorizontalMidRegion
