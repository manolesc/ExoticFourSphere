import MonopoleEquations.ControlledCharts.TubeAndCornerChartProperties
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CornerChartTransitions
open MonopoleEquations.BubbleGluing

lemma smoothRamp_eq_zero_of_le {a s : ℝ} (h : s ≤ a) : smoothRamp a s = 0 := by
  simp [smoothRamp, Real.smoothTransition.zero_of_nonpos (by linarith : s - a ≤ 0)]

lemma smoothRamp_eq_self_of_add_one_le {a s : ℝ} (h : a + 1 ≤ s) : smoothRamp a s = s := by
  simp [smoothRamp, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ s - a)]

lemma logNorm_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a * b) = logNorm a + logNorm b := by
  simp only [logNorm, norm_mul]
  exact Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)

lemma logNorm_inv (a : ℂ) : logNorm a⁻¹ = -logNorm a := by simp [logNorm, Real.log_inv]

lemma logNorm_neg (a : ℂ) : logNorm (-a) = logNorm a := by simp [logNorm]

lemma logNorm_sq (a : ℂ) : logNorm (a ^ 2) = 2 * logNorm a := by simp [logNorm, Real.log_pow]

lemma ne_of_norm_lt_one_of_one_le_norm {z a : ℂ} (hs : ‖z‖ < 1) (ha : 1 ≤ ‖a‖) : z ≠ a := fun e => by rw [e] at hs; linarith

lemma isHolomorphicWithSignAt_one_fst_map_snd {g : ℂ → ℂ} {d : ℂ} {z : ComplexTwoSpace} (hg : AnalyticAt ℂ g z.2) (hd : HasDerivAt g d z.2) (h0 : d ≠ 0) :
    IsHolomorphicWithSignAt (fun z : ComplexTwoSpace => (z.1, g z.2)) 1 z := by
  left
  refine ⟨rfl, ?_, ?_⟩
  · exact analyticAt_fst.prod (hg.comp analyticAt_snd)
  · have hF : HasFDerivAt (fun z : ComplexTwoSpace => (z.1, g z.2))
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod (d • ContinuousLinearMap.snd ℂ ℂ ℂ)) z :=
      hasFDerivAt_fst.prodMk (hd.comp_hasFDerivAt z hasFDerivAt_snd)
    simp [complexDerivDet, hF.fderiv, h0]

lemma isHolomorphicWithSignAt_one_mul_snd_map_snd {g : ℂ → ℂ} {d : ℂ} {z : ComplexTwoSpace} (hg : AnalyticAt ℂ g z.2) (hd : HasDerivAt g d z.2) (h0 : d ≠ 0)
    (hz : z.2 ≠ 0) : IsHolomorphicWithSignAt (fun z : ComplexTwoSpace => (z.1 * z.2, g z.2)) 1 z := by
  left
  refine ⟨rfl, ?_, ?_⟩
  · exact (analyticAt_fst.mul analyticAt_snd).prod (hg.comp analyticAt_snd)
  · have hF : HasFDerivAt (fun z : ComplexTwoSpace => (z.1 * z.2, g z.2))
        ((z.1 • ContinuousLinearMap.snd ℂ ℂ ℂ + z.2 • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
          (d • ContinuousLinearMap.snd ℂ ℂ ℂ)) z :=
      (hasFDerivAt_fst.mul hasFDerivAt_snd).prodMk (hd.comp_hasFDerivAt z hasFDerivAt_snd)
    simp [complexDerivDet, hF.fderiv, h0, hz]

def cornerIndex (b : Bool) : Fin 3 := if b then 2 else 1
def cornerMultiplicity (b : Bool) (j : Fin 3) : ℝ := if b then ![1, 1, 2] j else ![2, 2, 1] j
def neighborChartMap (b : Bool) (j : Fin 3) (z : ComplexTwoSpace) : ComplexTwoSpace :=
  if b then ![(z.1, 2 * z.2 / (2 + z.2)), (z.1, z.2⁻¹ + 1 / 2), (z.1 * z.2, (2 - z.2 ^ 2) / (2 + z.2 ^ 2))] j
  else ![(z.1, z.2), (z.1 * z.2, z.2⁻¹), (z.1, (2 + z.2) / (2 - z.2))] j
def neighborChartDepth (b : Bool) (j : Fin 3) (w : ℂ) : ℝ :=
  if b then ![-logNorm (transitionAtZero w), -logNorm (transitionAtInfinity w), -logNorm (localCoordAtOne w)] j else ![-2 * logNorm w, 2 * logNorm w, -logNorm (localCoordAtOne w)] j

lemma cornerCoordinates_eq_neighborChartMap (D : TubeFace) (j : Fin 3) : cornerCoordinates D j = neighborChartMap (isVertical D) j := rfl
lemma endDepth_eq_neighborChartDepth (D : TubeFace) (j : Fin 3) : endDepth D j = neighborChartDepth (isVertical D) j := rfl
lemma neighborFaceMultiplicity_eq_cornerMultiplicity (D : TubeFace) (j : Fin 3) : neighborFaceMultiplicity D j = cornerMultiplicity (isVertical D) j := by
  cases D <;> fin_cases j <;> simp [neighborFaceMultiplicity, faceMultiplicity, neighborFace, isVertical, cornerMultiplicity]

structure NeighborChartCorrespondence (b : Bool) (j : Fin 3) : Prop where
  image_spec_of_norm_lt_one : ∀ z : ComplexTwoSpace, z.1 ≠ 0 → z.2 ≠ 0 → ‖z.2‖ < 1 →
    (neighborChartMap b j z).1 ≠ 0 ∧ (neighborChartMap b j z).2 ≠ 0 ∧ (neighborChartMap b j z).2 ≠ 1 ∧
    neighborChartDepth b j (neighborChartMap b j z).2 = -(cornerMultiplicity b j * logNorm z.2) ∧
    logNorm (neighborChartMap b j z).1 = logNorm z.1 + (if j = cornerIndex b then logNorm z.2 else 0) ∧
    IsHolomorphicWithSignAt (neighborChartMap b j) 1 z ∧ ∀ z', neighborChartMap b j z' = neighborChartMap b j z → z' = z ∨ z' = -z
  exists_preimage_of_depth_pos : ∀ p : ComplexTwoSpace, p.1 ≠ 0 → 0 < neighborChartDepth b j p.2 → ∃ z : ComplexTwoSpace, z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ neighborChartMap b j z = p ∧
    neighborChartDepth b j p.2 = -(cornerMultiplicity b j * logNorm z.2) ∧ logNorm p.1 = logNorm z.1 + (if j = cornerIndex b then logNorm z.2 else 0)

lemma neighborChartCorrespondence_horizontal_end_zero : NeighborChartCorrespondence false 0 := by
  have hc : neighborChartMap false 0 = fun z : ComplexTwoSpace => (z.1, (fun x : ℂ => x) z.2) := by funext z; simp [neighborChartMap]
  have hb : neighborChartDepth false 0 = fun w => -2 * logNorm w := by funext w; simp [neighborChartDepth]
  have hm : cornerMultiplicity false 0 = 2 := by simp [cornerMultiplicity]
  have hg : cornerIndex false = 1 := rfl
  constructor
  · intro z h1 h2 hs
    rw [hc, hb, hm, hg]
    refine ⟨h1, h2, ne_of_norm_lt_one_of_one_le_norm hs (by simp), by ring, by simp, isHolomorphicWithSignAt_one_fst_map_snd analyticAt_id (hasDerivAt_id _) one_ne_zero, ?_⟩
    intro z' e; left; simpa using e
  · intro p h1 h0
    rw [hb] at h0
    have hw : p.2 ≠ 0 := by intro e; simp [e, logNorm] at h0
    refine ⟨p, h1, hw, by rw [hc], by rw [hb, hm]; ring, by rw [hg]; simp⟩

lemma neighborChartCorrespondence_vertical_end_zero : NeighborChartCorrespondence true 0 := by
  have hc : neighborChartMap true 0 = fun z : ComplexTwoSpace => (z.1, (fun x : ℂ => 2 * x / (2 + x)) z.2) := by funext z; simp [neighborChartMap]
  have hb : neighborChartDepth true 0 = fun w => -logNorm (transitionAtZero w) := by funext w; simp [neighborChartDepth]
  have hm : cornerMultiplicity true 0 = 1 := by simp [cornerMultiplicity]
  have hg : cornerIndex true = 2 := rfl
  constructor
  · intro z h1 h2 hs
    rw [hc, hb, hm, hg]
    have e2 : 2 + z.2 ≠ 0 := fun e => ne_of_norm_lt_one_of_one_le_norm hs (a := -2) (by simp) (by linear_combination e)
    have e3 : z.2 ≠ 2 := ne_of_norm_lt_one_of_one_le_norm hs (by simp)
    have hv : transitionAtZero (2 * z.2 / (2 + z.2)) = z.2 := by
      have : (2 : ℂ) - 2 * z.2 / (2 + z.2) = 4 / (2 + z.2) := by field_simp; ring
      rw [transitionAtZero, this]; field_simp; norm_num
    refine ⟨h1, div_ne_zero (mul_ne_zero two_ne_zero h2) e2, ?_, by simp [hv], by simp, ?_, ?_⟩
    · intro e; rw [div_eq_one_iff_eq e2] at e; exact e3 (by linear_combination e)
    · refine isHolomorphicWithSignAt_one_fst_map_snd (g := fun x : ℂ => 2 * x / (2 + x)) ?_ ?_ (d := 4 / (2 + z.2) ^ 2) (div_ne_zero (by norm_num) (pow_ne_zero 2 e2))
      · exact (analyticAt_const.mul analyticAt_id).div (analyticAt_const.add analyticAt_id) e2
      · have := ((hasDerivAt_id z.2).const_mul (2 : ℂ)).div ((hasDerivAt_id z.2).const_add (2 : ℂ)) e2
        exact HasDerivAt.congr_deriv (f := fun x : ℂ => 2 * x / (2 + x)) this (by simp only [id]; ring)
    · intro z' e
      simp only [Prod.mk.injEq] at e
      obtain ⟨ea, eb⟩ := e
      left
      by_cases e2' : 2 + z'.2 = 0
      · rw [e2', div_zero] at eb
        exact absurd eb.symm (div_ne_zero (mul_ne_zero two_ne_zero h2) e2)
      · rw [div_eq_div_iff e2' e2] at eb
        exact Prod.ext ea (by linear_combination eb / 4)
  · intro p h1 h0
    rw [hb] at h0
    have hv : transitionAtZero p.2 ≠ 0 := by intro e; simp [e, logNorm] at h0
    have hw2 : 2 - p.2 ≠ 0 := by intro e; apply hv; simp [transitionAtZero, e]
    refine ⟨(p.1, transitionAtZero p.2), h1, hv, ?_, by rw [hb, hm]; simp, by rw [hg]; simp⟩
    rw [hc]
    have : (2 : ℂ) + transitionAtZero p.2 = 4 / (2 - p.2) := by simp only [transitionAtZero]; field_simp; ring
    simp only [this]; simp only [transitionAtZero]; field_simp
    refine Prod.ext rfl ?_; show (2:ℂ) ^ 2 * p.2 / 4 = p.2; ring

lemma neighborChartCorrespondence_vertical_end_infinity : NeighborChartCorrespondence true 1 := by
  have hc : neighborChartMap true 1 = fun z : ComplexTwoSpace => (z.1, (fun x : ℂ => x⁻¹ + 1 / 2) z.2) := by funext z; simp [neighborChartMap]
  have hb : neighborChartDepth true 1 = fun w => -logNorm (transitionAtInfinity w) := by funext w; simp [neighborChartDepth]
  have hm : cornerMultiplicity true 1 = 1 := by simp [cornerMultiplicity]
  have hg : cornerIndex true = 2 := rfl
  constructor
  · intro z h1 h2 hs
    rw [hc, hb, hm, hg]
    have e2 : z.2 ≠ -2 := ne_of_norm_lt_one_of_one_le_norm hs (by simp)
    have e3 : z.2 ≠ 2 := ne_of_norm_lt_one_of_one_le_norm hs (by simp)
    have hv : transitionAtInfinity (z.2⁻¹ + 1 / 2) = z.2 := by simp only [transitionAtInfinity]; field_simp; ring
    refine ⟨h1, ?_, ?_, by show -logNorm (transitionAtInfinity (z.2⁻¹ + 1 / 2)) = -(1 * logNorm z.2); rw [hv]; ring, by simp, ?_, ?_⟩
    · intro e; apply e2; field_simp at e; linear_combination e
    · intro e; apply e3; field_simp at e; linear_combination -e
    · refine isHolomorphicWithSignAt_one_fst_map_snd (g := fun x : ℂ => x⁻¹ + 1 / 2) ?_ ?_ (d := -(z.2 ^ 2)⁻¹) (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 h2)))
      · exact (analyticAt_inv h2).add analyticAt_const
      · exact (hasDerivAt_inv h2).add_const _
    · intro z' e
      simp only [Prod.mk.injEq, add_left_inj, inv_inj] at e
      left; exact Prod.ext e.1 e.2
  · intro p h1 h0
    rw [hb] at h0
    have hv : transitionAtInfinity p.2 ≠ 0 := by intro e; simp [e, logNorm] at h0
    have hw2 : 2 * p.2 - 1 ≠ 0 := by intro e; apply hv; simp [transitionAtInfinity, e]
    refine ⟨(p.1, transitionAtInfinity p.2), h1, hv, ?_, by rw [hb, hm]; simp, by rw [hg]; simp⟩
    rw [hc]; simp only [transitionAtInfinity]; ext <;> simp <;> field_simp <;> ring

lemma neighborChartCorrespondence_horizontal_one : NeighborChartCorrespondence false 1 := by
  have hc : neighborChartMap false 1 = fun z : ComplexTwoSpace => (z.1 * z.2, (fun x : ℂ => x⁻¹) z.2) := by funext z; simp [neighborChartMap]
  have hb : neighborChartDepth false 1 = fun w => 2 * logNorm w := by funext w; simp [neighborChartDepth]
  have hm : cornerMultiplicity false 1 = 2 := by simp [cornerMultiplicity]
  have hg : cornerIndex false = 1 := rfl
  constructor
  · intro z h1 h2 hs
    rw [hc, hb, hm, hg]
    refine ⟨mul_ne_zero h1 h2, inv_ne_zero h2, ?_, by simp [logNorm_inv], by simp [logNorm_mul h1 h2], ?_, ?_⟩
    · intro e; exact ne_of_norm_lt_one_of_one_le_norm hs (a := 1) (by simp) (inv_eq_one.1 e)
    · exact isHolomorphicWithSignAt_one_mul_snd_map_snd (analyticAt_inv h2) (hasDerivAt_inv h2) (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 h2))) h2
    · intro z' e
      simp only [Prod.mk.injEq, inv_inj] at e
      obtain ⟨ea, eb⟩ := e
      rw [eb] at ea
      left; exact Prod.ext (mul_right_cancel₀ h2 ea) eb
  · intro p h1 h0
    rw [hb] at h0
    have hw : p.2 ≠ 0 := by intro e; simp [e, logNorm] at h0
    refine ⟨(p.1 * p.2, p.2⁻¹), mul_ne_zero h1 hw, inv_ne_zero hw, ?_, by rw [hb, hm]; simp [logNorm_inv],
      by rw [hg]; simp [logNorm_mul h1 hw, logNorm_inv]⟩
    rw [hc]; ext <;> simp [hw]

end MonopoleEquations.CornerChartTransitions
