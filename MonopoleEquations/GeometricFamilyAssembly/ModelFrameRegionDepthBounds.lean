import MonopoleEquations.GeometricFamilyAssembly.TubeLogWeight
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Metric Filter FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.ModelFrameRegionBounds
open MonopoleEquations.BubbleGluing MonopoleEquations.GluedDepthEstimates
variable {c : ConstantChoice} {g : GluingData}

theorem two_le_depthThreshold (h : ConstantGluingHypotheses c g) : 2 ≤ depthThreshold c.parameters := by
  have c0 := h.cutoffProfileProperties.tubeRadius_bounds.2.1; have c1 := h.cutoffProfileProperties.tubeRadius_bounds.2.2.1
  rw [h.params_eq] at c0 c1
  have : 1 ≤ Real.log (10 / c.parameters.cutoffRadius) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ c0]; nlinarith [Real.exp_one_lt_d9]
  unfold depthThreshold; linarith

theorem max_sub_le_smoothRamp {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : max s 0 - (a + 1) ≤ smoothRamp a s := by
  by_cases h : a + 1 ≤ s
  · rw [smoothRamp_eq_self_of_add_one_le a s h, max_eq_left (by linarith)]; linarith
  · have := smoothRamp_nonneg a s ha
    have : max s 0 ≤ a + 1 := max_le (by linarith) (by linarith)
    linarith

theorem initialDepth_le_terminalDepth_and_depth_large (h : ConstantGluingHypotheses c g) : 1 ≤ c.initialDepth ∧ c.initialDepth ≤ c.terminalDepth ∧ 1000 * (c.lengthOffset + c.initialDepth + 10) ≤ sixteenthRoot g.depth ∧ 1000 * sixteenthRoot g.depth ≤ g.depth := by
  have := two_le_depthThreshold h
  refine ⟨by linarith [h.two_mul_depthThreshold_add_two_le], by linarith [h.two_mul_depthThreshold_add_two_le, h.two_mul_initialDepth_add_four_le, h.four_mul_depthBound_le], by linarith [h.constants_le_sixteenthRoot, h.two_mul_depthThreshold_add_two_le, h.two_mul_initialDepth_add_four_le, h.four_mul_depthBound_le], h.sixteenthRoot_le_depth⟩

theorem mem_tube_of_depth_ne_zero (h : ConstantGluingHypotheses c g) {D : TubeFace} {u : ComplexTwoSpace} (hu : u ∈ genericLocus) (hl : c.depth D u ≠ 0) : u ∈ BubbleGluing.tube g.params D := by
  obtain ⟨p, hp, e, -⟩ := (h.depth_of_mem_genericLocus D u hu).2.2.2 hl
  rw [h.params_eq]; exact ⟨p, hp, e⟩

theorem exists_mem_deepLocus_of_le_depth (h : ConstantGluingHypotheses c g) {D : TubeFace} {u : ComplexTwoSpace} (hu : u ∈ g.middleDomain) (hl : 2 * c.initialDepth + 3 ≤ c.depth D u) :
    ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u ∧ g.fromNormalized D p ∈ c.deepLocus D ∧ tubeChart c.parameters D (g.fromNormalized D p) = u ∧ p.1 ≠ 0 ∧
      -(g.depth / 1000) < logNorm p.1 := by
  obtain ⟨q, hq, e⟩ := (h.depth_of_mem_genericLocus D u hu.1).2.2.1 hl
  have d := (h.mem_tubeDomain_of_tubeLogWeight_ge D q hq.1 hq.2.1 hq.2.2.1 (by linarith [hq.2.2.2])).1
  obtain ⟨p, hp, rfl⟩ := h.fromNormalizedProperties.exists_fromNormalized_eq D q (h.params_eq ▸ d)
  have e' : g.normalizedTubeChart D p = u := by rw [GluingData.normalizedTubeChart, h.params_eq]; exact e
  have := hu.2.1 D p hp e'
  refine ⟨p, hp, e', hq, e, h.fromNormalizedProperties.fst_ne_zero_of_mem_normalizedTubeDomain D p hp, ?_⟩
  rw [logNorm_eq_scaledLogNorm_mul g (by linarith [h.hundredThousand_le_depth])]; nlinarith [h.hundredThousand_le_depth]

theorem log_sub_seven_le_log_of_le_eight_mul {x y : ℝ} (hy : 0 < y) (h : y ≤ 8 * x) : Real.log y - 7 ≤ Real.log x := by
  have : Real.log y ≤ Real.log (8 * x) := Real.log_le_log hy h
  rw [Real.log_mul (by norm_num) (by linarith)] at this
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)]

theorem logNorm_cutoffOneSub_inv_lower_bounds (h : ConstantGluingHypotheses c g) {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) :
    (1 / 2 ≤ ‖w - 1‖ → -7 ≤ logNorm (cutoffOneSubAtThreePoints w⁻¹)) ∧ (‖w - 1‖ < 1 / 2 → logNorm (localCoordAtOne w) - 7 ≤ logNorm (cutoffOneSubAtThreePoints w⁻¹)) := by
  have s := (h.cutoffProfileProperties.norm_cutoffOneSub_comparable w⁻¹ (inv_ne_zero h0)).1
  have n0 := norm_pos_iff.mpr h0
  have n1 : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
  rw [show 1 - w⁻¹ = (w - 1) / w by field_simp, norm_div] at s
  have t : ‖w‖ ≤ ‖w - 1‖ + 1 := by simpa using norm_add_le (w - 1) 1
  have s' : ‖w - 1‖ ≤ 2 * ‖cutoffOneSubAtThreePoints w⁻¹‖ * ‖w‖ := by rw [div_div, div_le_iff₀ (by positivity)] at s; linarith
  have p0 := norm_nonneg (cutoffOneSubAtThreePoints w⁻¹)
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have := log_sub_seven_le_log_of_le_eight_mul (x := ‖cutoffOneSubAtThreePoints w⁻¹‖) one_pos (by nlinarith)
    simpa [logNorm] using this
  · have u : 3 / 2 ≤ ‖w + 1‖ := by
      have := norm_sub_le (w + 1) (w - 1)
      rw [show w + 1 - (w - 1) = 2 by ring] at this; norm_num at this; linarith
    have x : ‖localCoordAtOne w‖ = 2 * ‖w - 1‖ / ‖w + 1‖ := by simp [localCoordAtOne]
    refine log_sub_seven_le_log_of_le_eight_mul (by rw [x]; positivity) ?_
    rw [x, div_le_iff₀ (by linarith)]; nlinarith

theorem depth_horizontalNeg_le (h : ConstantGluingHypotheses c g) {u : ComplexTwoSpace} (hu : u ∈ g.middleDomain) : c.depth .horizontalNeg u ≤ 4 * g.depth ∧
    (0 < c.depth .verticalDeck u + c.depth .verticalInvDeck u → c.depth .horizontalNeg u ≤ 5 / 4 * g.depth) := by
  obtain ⟨a1, -, a3, a4⟩ := initialDepth_le_terminalDepth_and_depth_large h
  have hA := h.one_le_lengthOffset
  by_cases hl : 2 * c.initialDepth + 3 ≤ c.depth .horizontalNeg u
  swap
  · constructor <;> intros <;> linarith [not_le.mp hl]
  obtain ⟨p, hp, e, dp, e', n, l⟩ := exists_mem_deepLocus_of_le_depth h hu hl
  obtain ⟨k1, k2, -⟩ := h.depth_tubeChart_of_mem_deepLocus _ _ dp
  rw [e'] at k1 k2
  have ne : cutoffOneSubAtThreePoints p.2⁻¹ ≠ 0 := h.cutoffProfileProperties.cutoffOneSub_ne_zero _ (inv_ne_zero hp.1) (fun x => hp.2.1 (inv_eq_one.mp x))
  obtain ⟨m1, m2⟩ := logNorm_fromNormalized_horizontalNeg g p n ne
  obtain ⟨q1, q2⟩ := logNorm_cutoffOneSub_inv_lower_bounds h hp.1 hp.2.1
  have t := smoothRamp_nonneg c.initialDepth (2 * logNorm (g.fromNormalized .horizontalNeg p).2) (by linarith)
  rw [k1, tubeLogWeight_of_not_isVertical _ _ rfl, m1]
  by_cases w : 1 / 2 ≤ ‖p.2 - 1‖
  · constructor <;> intros <;> linarith [q1 w]
  have w' := not_le.mp w
  constructor
  · have := (((h.normalizedTubeChart_mem_middleDomain_iff _ p hp).mp (e ▸ hu)).2 2).1
    simp only [neighborLogRadius, GluingData.neighborOffset, Matrix.cons_val] at this
    have z := logNorm_eq_scaledLogNorm_mul g (by linarith) (localCoordAtOne p.2)
    nlinarith [q2 w']
  · intro pos
    exfalso
    have n1 : 1 / 2 < ‖p.2‖ := by have := norm_sub_norm_le (1 : ℂ) (1 - p.2); rw [norm_sub_rev] at w'; simp at this; linarith
    have n2 : ‖p.2‖ < 3 / 2 := by have := norm_add_le (p.2 - 1) 1; simp at this; linarith
    have l1 := Real.one_sub_inv_le_log_of_pos (show 0 < ‖p.2‖ by linarith)
    have l2 := Real.log_le_sub_one_of_pos (show 0 < ‖p.2‖ by linarith)
    have i1 : ‖p.2‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have s := two_le_depthThreshold h
    have z0 := k2 0; have z1 := k2 1
    simp only [neighborFace, ConstantChoice.neighbourDepth, endDepth, isVertical, Bool.false_eq_true, if_false, Matrix.cons_val_zero,
      Matrix.cons_val_one, m2] at z0 z1
    rw [smoothRamp_eq_zero_of_le _ _ (by unfold logNorm; linarith [h.two_mul_depthThreshold_add_two_le])] at z0 z1
    linarith

theorem depth_le_four_mul (h : ConstantGluingHypotheses c g) {u : ComplexTwoSpace} (hu : u ∈ g.middleDomain) (D : TubeFace) : c.depth D u ≤ 4 * g.depth := by
  obtain ⟨a1, -, a3, a4⟩ := initialDepth_le_terminalDepth_and_depth_large h
  have hA := h.one_le_lengthOffset
  by_cases hl : 2 * c.initialDepth + 3 ≤ c.depth D u
  swap
  · linarith [not_le.mp hl]
  obtain ⟨p, hp, e, dp, e', n, l⟩ := exists_mem_deepLocus_of_le_depth h hu hl
  have k1 := (h.depth_tubeChart_of_mem_deepLocus _ _ dp).1
  rw [e'] at k1
  have t := fun s => max_sub_le_smoothRamp (a := c.initialDepth) (by linarith) s
  have ph := h.cutoffProfileProperties.smoothRamp_nonneg_and_le_max
  have V : ∀ D, (D = .vertical ∨ D = .verticalDeck ∨ D = .verticalInv) → tubeLogWeight c.initialDepth D (g.fromNormalized D p) ≤ 4 * g.depth := fun D hD => by
    obtain ⟨m1, m2⟩ := logNorm_fromNormalized_vertical g D hD p n
    rw [tubeLogWeight_of_isVertical _ _ (by rcases hD with rfl | rfl | rfl <;> rfl), m1, m2, neckProfileAtZero]
    linarith [t (-logNorm (localCoordAtOne p.2)), (ph (-logNorm (localCoordAtOne p.2))).2, (ph (-logNorm (transitionAtZero p.2))).1, le_max_right (-logNorm (localCoordAtOne p.2)) 0]
  have W : ∀ D, (D = .horizontal ∨ D = .horizontalNegDeck) → tubeLogWeight c.initialDepth D (g.fromNormalized D p) ≤ 4 * g.depth := fun D hD => by
    obtain ⟨m1, m2⟩ := logNorm_fromNormalized_horizontal g D hD p n
    rw [tubeLogWeight_of_not_isVertical _ _ (by rcases hD with rfl | rfl <;> rfl), m1]
    linarith [smoothRamp_nonneg c.initialDepth (2 * logNorm (g.fromNormalized D p).2) (by linarith)]
  cases D
  case horizontalNeg => exact (depth_horizontalNeg_le h hu).1
  case verticalInvDeck =>
    obtain ⟨m1, m2⟩ := logNorm_fromNormalized_verticalInvDeck g p n
    rw [k1, tubeLogWeight_of_isVertical _ _ rfl, m1, m2, neckProfileAtInfinity]
    linarith [t (-logNorm (localCoordAtOne p.2)), (ph (-logNorm (localCoordAtOne p.2))).2, (ph (-logNorm (transitionAtInfinity p.2))).1, le_max_right (-logNorm (localCoordAtOne p.2)) 0]
  case horizontalDeck =>
    have ne := h.cutoffProfileProperties.cutoffOneSub_ne_zero _ hp.1 hp.2.1
    obtain ⟨m1, m2⟩ := logNorm_fromNormalized_horizontalDeck g p n ne
    have s := (h.cutoffProfileProperties.norm_cutoffOneSub_comparable _ hp.1).2
    have s1 : ‖(1 : ℂ) - p.2‖ ≤ 1 + ‖p.2‖ := by simpa using norm_sub_le (1 : ℂ) p.2
    have b : logNorm (cutoffOneSubAtThreePoints p.2) ≤ max (2 * logNorm p.2) 0 / 2 + 7 := by
      rcases le_total ‖p.2‖ 1 with w | w
      · have := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr ne)
        unfold logNorm; linarith [le_max_right (2 * Real.log ‖p.2‖) 0]
      · have := log_sub_seven_le_log_of_le_eight_mul (x := ‖p.2‖) (norm_pos_iff.mpr ne) (by linarith)
        unfold logNorm; linarith [le_max_left (2 * Real.log ‖p.2‖) 0]
    rw [k1, tubeLogWeight_of_not_isVertical _ _ rfl, m1, m2]
    linarith [t (2 * logNorm p.2)]
  all_goals rw [k1]; first | exact V _ (by decide) | exact W _ (by decide)

theorem prod_add_depth_le (h : ConstantGluingHypotheses c g) : ∀ u ∈ g.middleDomain, ∏ D, (c.lengthOffset + c.depth D u) ≤ 100 * c.lengthOffset ^ 6 * g.depth ^ 2 := by
  intro u hu
  classical
  obtain ⟨a1, -, a3, a4⟩ := initialDepth_le_terminalDepth_and_depth_large h
  have hA := h.one_le_lengthOffset
  let T := Finset.univ.filter fun D => c.depth D u ≠ 0
  have card : T.card ≤ 2 := by
    by_contra hc
    obtain ⟨x, y, z, hx, hy, hz, n1, n2, n3⟩ := Finset.two_lt_card_iff.mp (not_le.mp hc)
    rcases h.tubeNeighborProperties.eq_or_eq_or_eq_of_mem_tube x y z u (mem_tube_of_depth_ne_zero h hu.1 (Finset.mem_filter.mp hx).2) (mem_tube_of_depth_ne_zero h hu.1 (Finset.mem_filter.mp hy).2)
      (mem_tube_of_depth_ne_zero h hu.1 (Finset.mem_filter.mp hz).2) with e | e | e <;> contradiction
  obtain ⟨T', sub, -, c2⟩ := Finset.exists_subsuperset_card_eq (n := 2) T.subset_univ card (by decide)
  rw [← Finset.prod_mul_prod_compl T']
  have p1 : ∏ D ∈ T', (c.lengthOffset + c.depth D u) ≤ (10 * g.depth) ^ 2 := by
    rw [← c2]
    refine (Finset.prod_le_prod (fun D _ => by linarith [(h.depth_of_mem_genericLocus D u hu.1).2.1]) fun D _ => ?_).trans
      (Finset.prod_const (10 * g.depth)).le
    linarith [depth_le_four_mul h hu D]
  have p2 : ∏ D ∈ T'ᶜ, (c.lengthOffset + c.depth D u) = c.lengthOffset ^ 6 := by
    rw [Finset.prod_congr rfl (g := fun _ => c.lengthOffset) fun D hD => ?_, Finset.prod_const, Finset.card_compl, c2]
    · rfl
    · have : c.depth D u = 0 := by
        by_contra hc
        exact (Finset.mem_compl.mp hD) (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))
      rw [this, add_zero]
  rw [p2]
  nlinarith [pow_pos (show 0 < c.lengthOffset by linarith) 6]

theorem le_mul_and_mul_le_of_abs_log_sub_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : |Real.log y - Real.log x| ≤ 1 / 10) :
    y ≤ 10 / 9 * x ∧ 9 / 10 * x ≤ y := by
  rw [abs_le] at h
  have a := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  have b := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at a b
  rw [inv_div] at a
  have a' : 9 / 10 ≤ x / y := by linarith
  have b' : 9 / 10 ≤ y / x := by linarith
  rw [le_div_iff₀ hy] at a'; rw [le_div_iff₀ hx] at b'
  constructor <;> linarith

theorem mem_modelFrameRegion_of_abs_log_sub_le (h : ConstantGluingHypotheses c g) : ∀ u ∈ modelFrameRegion c g (3 / 2) (9 / 20), ∀ u' ∈ g.middleDomain,
    (∀ D, |Real.log (c.lengthOffset + c.depth D u') - Real.log (c.lengthOffset + c.depth D u)| ≤ 1 / 10) → u' ∈ modelFrameRegion c g 2 (2 / 5) := by
  rintro u ⟨hu, -, h23, h13⟩ u' hu' hl
  obtain ⟨a1, -, a3, a4⟩ := initialDepth_le_terminalDepth_and_depth_large h
  have hA := h.one_le_lengthOffset
  have r := fun D => le_mul_and_mul_le_of_abs_log_sub_le (by linarith [(h.depth_of_mem_genericLocus D u hu.1).2.1]) (by linarith [(h.depth_of_mem_genericLocus D u' hu'.1).2.1]) (hl D)
  have k23 : c.depth .horizontalDeck u' < 2 * sixteenthRoot g.depth := by linarith [(r .horizontalDeck).1]
  rcases h13 with h13 | h13
  · have : c.depth .horizontalNeg u' < 2 * sixteenthRoot g.depth := by linarith [(r .horizontalNeg).1]
    exact ⟨hu', ⟨by linarith, by linarith⟩, k23, Or.inl this⟩
  · have : 2 / 5 * g.depth < c.depth .verticalDeck u' + c.depth .verticalInvDeck u' := by linarith [(r .verticalDeck).2, (r .verticalInvDeck).2]
    exact ⟨hu', ⟨(depth_horizontalNeg_le h hu').2 (by linarith), by linarith⟩, k23, Or.inr this⟩

theorem two_fifths_mul_lt_depth_of_isVertical (h : ConstantGluingHypotheses c g) {D : TubeFace} (hD : isVertical D = true) {p : ComplexTwoSpace} (hp : p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1) {j : Fin 3}
    (hj : j ≠ 2) (h1 : g.depth / 4 ≤ -logNorm p.1) (h2 : g.depth / 4 ≤ endDepth D j p.2) : 2 / 5 * g.depth < c.depth D (tubeChart c.parameters D p) := by
  obtain ⟨a1, -, a3, a4⟩ := initialDepth_le_terminalDepth_and_depth_large h
  have hA := h.one_le_lengthOffset; have s := two_le_depthThreshold h; have s1 := h.two_mul_depthThreshold_add_two_le
  have b := h.endDepth_le_two_of_depthThreshold_le D p.2 j 2 hj (by linarith)
  simp only [endDepth, hD, if_true, Matrix.cons_val] at b
  have r : ∀ a, 2 ≤ a → tubeLogWeight a D p = -2 * logNorm p.1 := fun a ha => by
    rw [tubeLogWeight_of_isVertical _ _ hD, smoothRamp_eq_zero_of_le _ _ (by linarith)]; ring
  rw [(h.depth_tubeChart_of_mem_deepLocus D p ⟨hp.1, hp.2.1, hp.2.2, by rw [r _ s]; linarith⟩).1, r _ (by linarith)]
  linarith

theorem mem_modelFrameRegion_of_sectorGluing (h : ConstantGluingHypotheses c g) : ∀ a b, g.SectorGluing a b → a.2 ∈ modelFrameRegion c g 2 (2 / 5) := by
  rintro ⟨_, u⟩ ⟨_, κ⟩ ⟨i, -, -, -, hu, ⟨k1, k2, k3⟩, t', p, hp, e, hκ⟩
  simp only at hu k1 k2 k3 t' e hκ ⊢
  obtain ⟨a1, -, a3, a4⟩ := initialDepth_le_terminalDepth_and_depth_large h
  have hA := h.one_le_lengthOffset; have hL := h.hundredThousand_le_depth
  have out : ∀ E, E ≠ (g.sectors i).chartFace → E ≠ (g.sectors i).adjacentFace → c.depth E u = 0 := fun E n1 n2 => by
    by_contra hc
    rcases h.tubeNeighborProperties.eq_or_eq_or_eq_of_mem_tube _ _ _ u (mem_tube_of_depth_ne_zero h hu.1 hc) ⟨p, hp, e⟩ t' with x | x | x
    exacts [n1 x, n2 x, by fin_cases i <;> simp [GluingData.sectors] at x]
  have z23 : c.depth .horizontalDeck u = 0 := out _ (by fin_cases i <;> simp [GluingData.sectors]) (by fin_cases i <;> simp [GluingData.sectors])
  have fin : 2 / 5 * g.depth < c.depth .verticalDeck u + c.depth .verticalInvDeck u → u ∈ modelFrameRegion c g 2 (2 / 5) := fun x =>
    ⟨hu, ⟨(depth_horizontalNeg_le h hu).2 (by linarith), by linarith⟩, by linarith, Or.inr x⟩
  have fin0 : c.depth .horizontalNeg u = 0 → u ∈ modelFrameRegion c g 2 (2 / 5) := fun x =>
    ⟨hu, ⟨by linarith, by linarith⟩, by linarith, Or.inl (by linarith)⟩
  rw [GluingData.scaledLogNormRadius, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_lt, abs_lt] at k3
  have l1 := logNorm_eq_scaledLogNorm_mul g (by linarith) κ.1
  have l2 := logNorm_eq_scaledLogNorm_mul g (by linarith) κ.2
  have b1 : |logNorm κ.1| ≤ g.depth / 25 := abs_le.mpr ⟨by nlinarith [k3.1.1], by nlinarith [k3.1.2]⟩
  have b2 : |logNorm κ.2| ≤ g.depth / 25 := abs_le.mpr ⟨by nlinarith [k3.2.1], by nlinarith [k3.2.2]⟩
  rw [abs_le] at b1 b2
  have Q0 : (g.expNegTwoThirdsDepth : ℂ) ≠ 0 := ofReal_exp_ne_zero _
  have lQ : logNorm (g.expNegTwoThirdsDepth : ℂ) = -2 * g.depth / 3 := logNorm_ofReal_exp _
  have n25 := (h.depth_of_mem_genericLocus .verticalDeck u hu.1).2.1; have n45 := (h.depth_of_mem_genericLocus .verticalInvDeck u hu.1).2.1
  fin_cases i
  iterate 4 exact fin0 (out _ (by simp [GluingData.sectors]) (by simp [GluingData.sectors]))
  · simp only [GluingData.sectors, Fin.reduceFinMk, Matrix.cons_val] at hp e hκ
    subst hκ
    have p1 : conj p.1 ≠ 0 := by simpa using hp.1
    have p2 : conj (transitionAtZero p.2) ≠ 0 := fun x => k2 (by simp only [x]; simp)
    simp only at b1 b2
    rw [logNorm_div (neg_ne_zero.mpr (expNegDepth_ne_zero g)) (mul_ne_zero Q0 p1), logNorm_neg, logNorm_expNegDepth, logNorm_mul Q0 p1, lQ, logNorm_conj] at b1
    rw [logNorm_div (neg_ne_zero.mpr (pow_ne_zero _ (expNegDepth_ne_zero g))) (mul_ne_zero (mul_ne_zero Q0 (pow_ne_zero _ p1)) p2), logNorm_neg,
      sq, logNorm_mul (expNegDepth_ne_zero g) (expNegDepth_ne_zero g), logNorm_expNegDepth, logNorm_mul (mul_ne_zero Q0 (pow_ne_zero _ p1)) p2,
      logNorm_mul Q0 (pow_ne_zero _ p1), sq, logNorm_mul p1 p1, lQ, logNorm_conj, logNorm_conj] at b2
    have := two_fifths_mul_lt_depth_of_isVertical h (D := .verticalDeck) rfl ⟨hp.1, hp.2.2⟩ (j := 0) (by decide) (by linarith) (by simp [endDepth, isVertical]; linarith)
    rw [← h.params_eq, e] at this
    exact fin (by linarith)
  · simp only [GluingData.sectors, Fin.reduceFinMk, Matrix.cons_val] at hp e hκ
    subst hκ
    have p2 : -transitionAtInfinity p.2 ≠ 0 := fun x => k2 (by simp only [x]; simp)
    simp only at b1 b2
    rw [logNorm_div (neg_ne_zero.mpr (expNegDepth_ne_zero g)) (mul_ne_zero Q0 hp.1), logNorm_neg, logNorm_expNegDepth, logNorm_mul Q0 hp.1, lQ] at b1
    rw [logNorm_div p2 Q0, logNorm_neg, lQ] at b2
    have := two_fifths_mul_lt_depth_of_isVertical h (D := .verticalInvDeck) rfl ⟨hp.1, hp.2.2⟩ (j := 1) (by decide) (by linarith) (by simp [endDepth, isVertical]; linarith)
    rw [← h.params_eq, e] at this
    exact fin (by linarith)
end MonopoleEquations.ModelFrameRegionBounds
