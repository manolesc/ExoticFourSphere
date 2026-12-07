import MonopoleEquations.BubblingCompactness.GaugeTransformNormBounds
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusGaugeGluing

abbrev RealThreeSpace := EuclideanSpace ℝ (Fin 3)

def embedLastThreeCoords : RealThreeSpace →L[ℝ] RealFourSpace := piLpCLM ![0, piLpProj ℝ (0 : Fin 3), piLpProj ℝ 1, piLpProj ℝ 2]
def firstBasisVector : RealFourSpace := EuclideanSpace.single 0 1
def scaledCylinderMap (p : ℝ × ℝ × RealThreeSpace) : RealFourSpace := p.1 • (p.2.1 • firstBasisVector + embedLastThreeCoords p.2.2)

theorem scaledCylinderMap_zero (p : ℝ × ℝ × RealThreeSpace) : scaledCylinderMap p 0 = p.1 * p.2.1 := by simp [scaledCylinderMap, embedLastThreeCoords, firstBasisVector]
theorem scaledCylinderMap_one (p : ℝ × ℝ × RealThreeSpace) : scaledCylinderMap p 1 = p.1 * p.2.2 0 := by simp [scaledCylinderMap, embedLastThreeCoords, firstBasisVector]
theorem scaledCylinderMap_apply_two (p : ℝ × ℝ × RealThreeSpace) : scaledCylinderMap p 2 = p.1 * p.2.2 1 := by simp [scaledCylinderMap, embedLastThreeCoords, firstBasisVector]
theorem scaledCylinderMap_apply_three (p : ℝ × ℝ × RealThreeSpace) : scaledCylinderMap p 3 = p.1 * p.2.2 2 := by simp [scaledCylinderMap, embedLastThreeCoords, firstBasisVector]

theorem continuous_scaledCylinderMap : Continuous scaledCylinderMap := by unfold scaledCylinderMap; fun_prop

theorem norm_sq_realFourSpace (x : RealFourSpace) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
theorem norm_sq_realThreeSpace (x : RealThreeSpace) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

theorem mem_annulus_zero_iff {a b : ℝ} {x : RealFourSpace} : x ∈ annulus 0 a b ↔ a < ‖x‖ ∧ ‖x‖ < b := by
  simp only [annulus, mem_diff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le]
  exact and_comm

theorem isOpen_annulus (p : RealFourSpace) (a b : ℝ) : IsOpen (annulus p a b) := isOpen_ball.sdiff isClosed_closedBall

theorem continuous_apply_zero : Continuous fun x : RealFourSpace => x 0 := (piLpProj ℝ (0 : Fin 4)).continuous

def upperHalfAnnulus : Set RealFourSpace := annulus 0 (1 / 2) 2 ∩ {x | -‖x‖ / 2 < (1 : ℝ) * x 0}
def lowerHalfAnnulus : Set RealFourSpace := annulus 0 (1 / 2) 2 ∩ {x | -‖x‖ / 2 < (-1 : ℝ) * x 0}
def equatorialBand : Set RealFourSpace := annulus 0 (2 / 3) (3 / 2) ∩ {x | |x 0| < 1 / 5}
def compactEquatorialBand : Set RealFourSpace := scaledCylinderMap '' (Icc (3 / 5) (3 / 2) ×ˢ (Icc (-1 / 2) (1 / 2) ×ˢ sphere (0 : RealThreeSpace) 1))

theorem isOpen_upperHalfAnnulus : IsOpen upperHalfAnnulus :=
  (isOpen_annulus _ _ _).inter (isOpen_lt (by fun_prop) (continuous_const.mul continuous_apply_zero))
theorem isOpen_lowerHalfAnnulus : IsOpen lowerHalfAnnulus :=
  (isOpen_annulus _ _ _).inter (isOpen_lt (by fun_prop) (continuous_const.mul continuous_apply_zero))
theorem isOpen_equatorialBand : IsOpen equatorialBand :=
  (isOpen_annulus _ _ _).inter (isOpen_lt (continuous_abs.comp continuous_apply_zero) continuous_const)

theorem isCompact_compactEquatorialBand : IsCompact compactEquatorialBand :=
  (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_sphere 0 1))).image continuous_scaledCylinderMap

theorem isPreconnected_compactEquatorialBand : IsPreconnected compactEquatorialBand := by
  have h3 : 1 < Module.rank ℝ RealThreeSpace := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace]; simp
  exact (isPreconnected_Icc.prod (isPreconnected_Icc.prod
    (isConnected_sphere h3 (0 : RealThreeSpace) zero_le_one).isPreconnected)).image _ continuous_scaledCylinderMap.continuousOn

theorem compactEquatorialBand_subset_inter : compactEquatorialBand ⊆ upperHalfAnnulus ∩ lowerHalfAnnulus := by
  rintro _ ⟨⟨t, u, w⟩, ⟨⟨hs1, hs2⟩, ⟨hu1, hu2⟩, hw⟩, rfl⟩
  dsimp only at hs1 hs2 hu1 hu2 hw
  have hw1 : ‖w‖ = 1 := by simpa using hw
  have hw2 := norm_sq_realThreeSpace w
  rw [hw1] at hw2
  have hn := norm_sq_realFourSpace (scaledCylinderMap (t, u, w))
  simp only [scaledCylinderMap_zero, scaledCylinderMap_one, scaledCylinderMap_apply_two, scaledCylinderMap_apply_three] at hn ⊢
  have hn' : ‖scaledCylinderMap (t, u, w)‖ ^ 2 = t ^ 2 * (u ^ 2 + 1) := by rw [hn]; nlinarith [hw2]
  set n := ‖scaledCylinderMap (t, u, w)‖
  have n0 : 0 ≤ n := norm_nonneg _
  have hab : |t * u| < n / 2 := by
    apply abs_lt_of_sq_lt_sq _ (by positivity)
    have : u ^ 2 ≤ 1 / 4 := by nlinarith
    have : 0 < t ^ 2 := by positivity
    nlinarith
  have h1 : 1 / 2 < n := by nlinarith
  have h2 : n < 2 := by
    have : u ^ 2 ≤ 1 / 4 := by nlinarith
    have : t ^ 2 ≤ 9 / 4 := by nlinarith
    have : t ^ 2 * (u ^ 2 + 1) ≤ 45 / 16 := by nlinarith
    nlinarith
  rw [abs_lt] at hab
  have e : scaledCylinderMap (t, u, w) 0 = t * u := scaledCylinderMap_zero _
  refine ⟨⟨mem_annulus_zero_iff.2 ⟨h1, h2⟩, ?_⟩, ⟨mem_annulus_zero_iff.2 ⟨h1, h2⟩, ?_⟩⟩ <;>
    show _ < _ * scaledCylinderMap (t, u, w) 0 <;> rw [e] <;> linarith

theorem equatorialBand_subset_compactEquatorialBand : equatorialBand ⊆ compactEquatorialBand := by
  rintro x ⟨hx, hx0⟩
  obtain ⟨h1, h2⟩ := mem_annulus_zero_iff.1 hx
  simp only [mem_setOf_eq] at hx0
  have hn := norm_sq_realFourSpace x
  set q := x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
  set t := Real.sqrt q
  have hq0 : 0 ≤ q := by positivity
  have ht2 : t ^ 2 = q := Real.sq_sqrt hq0
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hx02 : x 0 ^ 2 < 1 / 25 := by
    have := abs_lt.1 hx0; nlinarith
  have hq1 : 9 / 25 < q := by nlinarith
  have ht1 : 3 / 5 < t := by nlinarith
  have htn : t < 3 / 2 := by nlinarith
  have htp : 0 < t := by linarith
  refine ⟨(t, x 0 / t, WithLp.toLp 2 ![x 1 / t, x 2 / t, x 3 / t]), ⟨⟨ht1.le, htn.le⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [le_div_iff₀ htp]; have := abs_lt.1 hx0; nlinarith
  · rw [div_le_iff₀ htp]; have := abs_lt.1 hx0; nlinarith
  · rw [mem_sphere_zero_iff_norm]
    have h := norm_sq_realThreeSpace (WithLp.toLp 2 ![x 1 / t, x 2 / t, x 3 / t] : RealThreeSpace)
    have : ‖(WithLp.toLp 2 ![x 1 / t, x 2 / t, x 3 / t] : RealThreeSpace)‖ ^ 2 = 1 := by
      rw [h]; simp; field_simp; linarith
    have h0 := norm_nonneg (WithLp.toLp 2 ![x 1 / t, x 2 / t, x 3 / t] : RealThreeSpace)
    nlinarith
  · ext i; fin_cases i <;> simp [scaledCylinderMap, embedLastThreeCoords, firstBasisVector] <;> field_simp

theorem single_one_mem_equatorialBand : (EuclideanSpace.single 1 1 : RealFourSpace) ∈ equatorialBand := by
  refine ⟨mem_annulus_zero_iff.2 ⟨?_, ?_⟩, ?_⟩ <;> simp <;> norm_num

def firstCoordCutoff (x : RealFourSpace) : ℝ := Real.smoothTransition (4 * piLpProj ℝ (0 : Fin 4) x + 1 / 2)

theorem contDiff_firstCoordCutoff : ContDiff ℝ ∞ firstCoordCutoff :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (piLpProj ℝ (0 : Fin 4)).contDiff).add contDiff_const)

theorem firstCoordCutoff_eq_one_of_le {x : RealFourSpace} (h : 1 / 8 ≤ x 0) : firstCoordCutoff x = 1 :=
  Real.smoothTransition.one_of_one_le (by simp; linarith)
theorem firstCoordCutoff_eq_zero_of_le {x : RealFourSpace} (h : x 0 ≤ -1 / 8) : firstCoordCutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by simp; linarith)
theorem firstCoordCutoff_nonneg (x : RealFourSpace) : 0 ≤ firstCoordCutoff x := Real.smoothTransition.nonneg _
theorem firstCoordCutoff_le_one (x : RealFourSpace) : firstCoordCutoff x ≤ 1 := Real.smoothTransition.le_one _

theorem exists_bound_fderiv_firstCoordCutoff : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closedBall (0 : RealFourSpace) 2, ∀ i,
    ‖fderiv ℝ firstCoordCutoff x (EuclideanSpace.single i 1)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : RealFourSpace) 2).exists_bound_of_continuousOn
    (contDiff_firstCoordCutoff.continuous_fderiv (by simp)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx i => ?_⟩
  refine ((fderiv ℝ firstCoordCutoff x).le_opNorm _).trans ?_
  simp only [PiLp.norm_single, norm_one, mul_one]
  exact (hC x hx).trans (le_max_left _ _)

end AnnulusGaugeGluing
end MonopoleEquations
