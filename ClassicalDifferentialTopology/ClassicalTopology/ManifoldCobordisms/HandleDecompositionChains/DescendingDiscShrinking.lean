import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.CocoreFlowBox
import ClassicalDifferentialTopology.ClassicalTopology.HomotopyTheory.HomotopyToHomologyMap
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Topology

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement NondegenerateHeightFunction

variable {n : ℕ} {C : ManifoldTriad.{0} n} {T : C.NondegenerateHeightFunction} {lam : ℕ} (P : T.CocoreData lam)

namespace NondegenerateHeightFunction.CocoreData

variable (Lc : P.CollarLevel) (w : P.BandWidth Lc.value)

theorem tendsto_flow_descendingDisc {u : EuclideanSpace ℝ (Fin lam)} (hu : ‖u‖ ≤ 1) :
    Tendsto (fun t => P.slabData.cutoffFlow t (P.adaptedChart.descendingDisc P.index_eq_negativeIndex_secondDerivative w.halfWidth_pos w.sumSq_le_subset_target Lc.value u)) atTop (𝓝 P.criticalPoint.toInterior) := by
  by_cases h : ‖u‖ ≤ 1 / 2
  · rw [P.adaptedChart.descendingDisc_of_norm_le P.index_eq_negativeIndex_secondDerivative w.halfWidth_pos w.sumSq_le_subset_target h]
    exact P.adaptedChart.tendsto_flow_descendingCellOfRescaledCoords P.index_eq_negativeIndex_secondDerivative w.halfWidth_pos w.sumSq_le_subset_target (by rw [norm_smul, Real.norm_two]; linarith)
  · rw [P.adaptedChart.descendingDisc_of_lt_norm P.index_eq_negativeIndex_secondDerivative w.halfWidth_pos w.sumSq_le_subset_target (not_le.1 h)]
    have hu0 : u ≠ 0 := by rintro rfl; simp at h
    have h1 : ‖‖u‖⁻¹ • u‖ ≤ 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
    have ht := P.adaptedChart.tendsto_flow_descendingCellOfRescaledCoords P.index_eq_negativeIndex_secondDerivative w.halfWidth_pos w.sumSq_le_subset_target h1
    simp_rw [← P.slabData.cutoffFlow_add]
    exact ht.comp (tendsto_atTop_add_const_right _ _ tendsto_id)

lemma heightFunction_descendingDisc_lt {u : EuclideanSpace ℝ (Fin lam)} (_hu : ‖u‖ ≤ 1) (hu0 : u ≠ 0) :
    P.slabData.heightFunction (P.adaptedChart.descendingDisc P.index_eq_negativeIndex_secondDerivative w.halfWidth_pos w.sumSq_le_subset_target Lc.value u) < P.slabData.heightFunction P.criticalPoint.toInterior := by
  set Q := P.adaptedChart.toCriticalPassageData P.index_eq_negativeIndex_secondDerivative w.halfWidth_pos w.sumSq_le_subset_target
  by_cases h : ‖u‖ ≤ 1 / 2
  · rw [P.adaptedChart.descendingDisc_of_norm_le P.index_eq_negativeIndex_secondDerivative w.halfWidth_pos w.sumSq_le_subset_target h]
    have h2u : ‖(2 : ℝ) • u‖ ≤ 1 := by rw [norm_smul, Real.norm_two]; linarith
    rw [Q.apply_descendingCellOfRescaledCoords h2u]
    have : 0 < ‖(2 : ℝ) • u‖ := norm_pos_iff.2 (smul_ne_zero two_ne_zero hu0)
    have : 0 < w.halfWidth * ‖(2 : ℝ) • u‖ ^ 2 := mul_pos w.halfWidth_pos (pow_pos this 2)
    linarith
  · rw [P.adaptedChart.descendingDisc_of_lt_norm P.index_eq_negativeIndex_secondDerivative w.halfWidth_pos w.sumSq_le_subset_target (not_le.1 h)]
    have h1 : ‖‖u‖⁻¹ • u‖ ≤ 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
    have h1' : ‖‖u‖⁻¹ • u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
    set x := Q.descendingCellOfRescaledCoords (‖u‖⁻¹ • u)
    have hFx : P.slabData.heightFunction x = P.slabData.heightFunction P.criticalPoint.toInterior - w.halfWidth := by rw [Q.apply_descendingCellOfRescaledCoords h1, h1']; ring
    have hxSat : x ∈ P.slabData.orbitsMeetingLevel Lc.value :=
      P.adaptedChart.descendingCellOfRescaledCoords_mem_saturation P.index_eq_negativeIndex_secondDerivative w.halfWidth_pos w.sumSq_le_subset_target Lc.criticalPointAboveLevel h1 (by rw [← norm_ne_zero_iff, h1']; exact one_ne_zero)
    have hτ : P.slabData.crossingTime Lc.value x < 0 := GradientSlabData.crossingTime_neg_of_lt hxSat (by rw [hFx]; exact w.value_lt_sub_halfWidth Lc)
    have hs : (2 * ‖u‖ - 1) * P.slabData.crossingTime Lc.value x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [not_le.1 h]) hτ.le
    calc P.slabData.heightFunction (P.slabData.cutoffFlow ((2 * ‖u‖ - 1) * P.slabData.crossingTime Lc.value x) x) ≤ P.slabData.heightFunction x := P.slabData.heightFunction_flow_le_heightFunction hs
      _ < P.slabData.heightFunction P.criticalPoint.toInterior := by rw [hFx]; linarith [w.halfWidth_pos]

omit Lc w in
lemma eq_or_mem_orbitsMeetingLevel_of_mem_ascendingPiece {a : ℝ} (w : P.BandWidth a) {z : ManifoldInterior n C.total} (hz : z ∈ P.ascendingPiece w.halfWidth) : z = P.criticalPoint.toInterior ∨ z ∈ P.slabData.orbitsMeetingLevel P.regularLevel := by
  rcases hz with hz | hz
  · by_cases hzp : z = P.criticalPoint.toInterior
    · exact Or.inl hzp
    · refine Or.inr (P.flowBoxBelow.mem_orbitsMeetingLevel_of_backward_limit z ?_ hzp)
      exact P.adaptedChart.tendsto_flow_backward_of_memUnstableSubspace hz.1 hz.2.1 fun r hr => P.smul_mem_chart_target_of_sumSq_le w (by linarith [hz.2.2, w.halfWidth_pos]) r hr
  · obtain ⟨σ, hσ, t, -, rfl⟩ := (P.mem_unstableSphereFlowOut_iff w).1 hz
    exact Or.inr ((P.slabData.flow_mem_orbitsMeetingLevel_iff t).2 (P.unstableSphere_subset_orbitsMeetingLevel w hσ))

omit Lc w in
lemma not_mem_orbitsMeetingLevel_of_tendsto {z q : ManifoldInterior n C.total} (hq : P.slabData.heightFunction q < P.regularLevel) (ht : Tendsto (fun t => P.slabData.cutoffFlow t z) atTop (𝓝 q)) :
    z ∉ P.slabData.orbitsMeetingLevel P.regularLevel := by
  rintro ⟨t₀, ht₀⟩
  have hlim : Tendsto (fun t => P.slabData.heightFunction (P.slabData.cutoffFlow t z)) atTop (𝓝 (P.slabData.heightFunction q)) := (P.slabData.contMDiff_heightFunction.continuous.tendsto q).comp ht
  have hle : P.slabData.heightFunction (P.slabData.cutoffFlow t₀ z) ≤ P.slabData.heightFunction q := (P.slabData.monotone_heightFunction_flow z).ge_of_tendsto hlim t₀
  linarith

theorem eq_zero_of_descendingDisc_mem_ascendingPiece {u : EuclideanSpace ℝ (Fin lam)} (hu : ‖u‖ ≤ 1)
    (hA : P.adaptedChart.descendingDisc P.index_eq_negativeIndex_secondDerivative w.halfWidth_pos w.sumSq_le_subset_target Lc.value u ∈ P.ascendingPiece w.halfWidth) : u = 0 := by
  have ht := P.tendsto_flow_descendingDisc Lc w hu
  rcases P.eq_or_mem_orbitsMeetingLevel_of_mem_ascendingPiece w hA with h | h
  · by_contra hu0
    have hlt := P.heightFunction_descendingDisc_lt Lc w hu hu0
    rw [h] at hlt
    exact lt_irrefl _ hlt
  · exact absurd h (P.not_mem_orbitsMeetingLevel_of_tendsto (by rw [P.heightFunction_toInterior_eq]; exact P.toFun_criticalPoint_lt_regularLevel) ht)

section

variable (Cat : Type*) [CategoryTheory.Category Cat] [CategoryTheory.Abelian Cat] [CategoryTheory.Limits.HasCoproducts.{0} Cat] (R : Cat)

def descendingDiscInSublevel : C(ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.disk lam, ↥(T.toFun ⁻¹' Iic P.regularLevel)) := w.discInSublevel Lc P.regularLevel w.add_halfWidth_le_regularLevel

lemma descendingDiscInSublevel_mapsTo :
    MapsTo (P.descendingDiscInSublevel Lc w) (ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.diskBoundary lam) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic Lc.value)) :=
  w.discInSublevel_mapsTo Lc P.regularLevel w.add_halfWidth_le_regularLevel le_rfl

lemma descendingDiscInSublevel_apply_coe (u : ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.disk lam) :
    ((P.descendingDiscInSublevel Lc w u : ↥(T.toFun ⁻¹' Iic P.regularLevel)) : C.total) = (P.adaptedChart.descendingDisc P.index_eq_negativeIndex_secondDerivative w.halfWidth_pos w.sumSq_le_subset_target Lc.value u.1).1 := rfl

def descendingDiscClass (k : ℕ) :
    ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.relativeSingularHomologyDisk Cat R lam k ⟶
      ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.relativeSingularHomology Cat R (ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic P.regularLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic Lc.value))) k :=
  ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.relativeSingularHomologyMapOfMapsTo Cat R (P.descendingDiscInSublevel Lc w) (P.descendingDiscInSublevel_mapsTo Lc w) k

end

section

open CategoryTheory CategoryTheory.Limits ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology
open scoped unitInterval

variable (Lc : P.CollarLevel) (w : P.BandWidth Lc.value)
variable (Cat : Type*) [Category Cat] [Abelian Cat] [HasCoproducts.{0} Cat] (R : Cat)

lemma eq_zero_of_mem_ascendingPieceInSublevel (u : disk lam) (h : P.descendingDiscInSublevel Lc w u ∈ P.ascendingPieceInSublevel w) : (u : EuclideanSpace ℝ (Fin lam)) = 0 := by
  obtain ⟨h', hA⟩ := h
  have heq : (⟨(P.descendingDiscInSublevel Lc w u).1, h'⟩ : ManifoldInterior n C.total) = P.adaptedChart.descendingDisc (P.index_eq_negativeIndex_secondDerivative) w.halfWidth_pos w.sumSq_le_subset_target Lc.value u.1 :=
    Subtype.ext rfl
  rw [heq] at hA
  exact P.eq_zero_of_descendingDisc_mem_ascendingPiece Lc w (mem_closedBall_zero_iff.1 u.2) hA

omit P Lc w in
lemma smul_mem_disk (c : ℝ) (hc : |c| ≤ 1) (u : disk lam) : c • u.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin lam)) 1 := by
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
  exact mul_le_one₀ hc (norm_nonneg _) (mem_closedBall_zero_iff.1 u.2)

def radialShrink (c : ℝ) (hc : |c| ≤ 1) : C(disk lam, disk lam) :=
  ⟨fun u => ⟨c • u.1, smul_mem_disk c hc u⟩, by
    exact ((continuous_const (y := c)).smul continuous_subtype_val).subtype_mk (smul_mem_disk c hc)⟩

@[simp] lemma radialShrink_coe (c : ℝ) (hc : |c| ≤ 1) (u : disk lam) : ((radialShrink (lam := lam) c hc u : disk lam) : EuclideanSpace ℝ (Fin lam)) = c • u.1 := rfl

lemma descendingDisc_half_smul (u : disk lam) :
    P.adaptedChart.descendingDisc (P.index_eq_negativeIndex_secondDerivative) w.halfWidth_pos w.sumSq_le_subset_target Lc.value ((1 / 2 : ℝ) • u.1) =
      P.adaptedChart.chart.symm (extendByZero (Real.sqrt w.halfWidth • WithLp.ofLp u.1)) := by
  have hu : ‖(1 / 2 : ℝ) • u.1‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [mem_closedBall_zero_iff.1 u.2]
  rw [P.adaptedChart.descendingDisc_of_norm_le (P.index_eq_negativeIndex_secondDerivative) w.halfWidth_pos w.sumSq_le_subset_target hu, smul_smul]
  norm_num
  rfl

lemma extendByZero_sqrt_smul_mem_target (u : disk lam) :
    extendByZero (d := Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (Real.sqrt w.halfWidth • WithLp.ofLp u.1) ∈ P.adaptedChart.chart.target := by
  apply w.sumSq_le_subset_target
  show sumSq _ ≤ 2 * w.halfWidth
  have hsq : sumSq (extendByZero (d := Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (Real.sqrt w.halfWidth • WithLp.ofLp u.1)) =
      w.halfWidth * ‖u.1‖ ^ 2 := by
    rw [sumSq_extendByZero (by have := P.index_add_coindex; omega), EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt w.halfWidth_pos.le, Real.norm_eq_abs, sq_abs]
  rw [hsq]
  have : ‖u.1‖ ^ 2 ≤ 1 := by
    have := mem_closedBall_zero_iff.1 u.2; nlinarith [norm_nonneg u.1]
  nlinarith [w.halfWidth_pos]

lemma descendingDiscInSublevel_radialShrink_coe (u : disk lam) :
    ((P.descendingDiscInSublevel Lc w (radialShrink (lam := lam) (1 / 2) (by norm_num) u) : ↥(T.toFun ⁻¹' Iic P.regularLevel)) : C.total) =
      (P.adaptedChart.chart.symm (extendByZero (Real.sqrt w.halfWidth • WithLp.ofLp u.1)) : ManifoldInterior n C.total).1 :=
  (P.descendingDiscInSublevel_apply_coe Lc w _).trans (by rw [radialShrink_coe]; exact congrArg Subtype.val (P.descendingDisc_half_smul Lc w u))

lemma descendingDiscInSublevel_radialShrink_mem_flowBoxInSublevel (u : disk lam) : P.descendingDiscInSublevel Lc w (radialShrink (lam := lam) (1 / 2) (by norm_num) u) ∈ P.flowBoxInSublevel w := by
  have ht := P.extendByZero_sqrt_smul_mem_target Lc w u
  have hcoe := P.descendingDiscInSublevel_radialShrink_coe Lc w u
  have hint : ((P.descendingDiscInSublevel Lc w (radialShrink (lam := lam) (1 / 2) (by norm_num) u) : ↥(T.toFun ⁻¹' Iic P.regularLevel)) : C.total) ∈ interiorSet (C := C) := by
    rw [hcoe]; exact (P.adaptedChart.chart.symm _).2
  refine ⟨hint, ?_⟩
  have heq : (⟨_, hint⟩ : ManifoldInterior n C.total) = P.adaptedChart.chart.symm (extendByZero (Real.sqrt w.halfWidth • WithLp.ofLp u.1)) := Subtype.ext hcoe
  rw [heq, P.mem_flowBox_iff w]
  have hsrc : P.adaptedChart.chart.symm (extendByZero (Real.sqrt w.halfWidth • WithLp.ofLp u.1)) ∈ P.adaptedChart.chart.source := P.adaptedChart.chart.map_target ht
  have hΦ : P.adaptedChart.chart (P.adaptedChart.chart.symm (extendByZero (Real.sqrt w.halfWidth • WithLp.ofLp u.1))) =
      extendByZero (Real.sqrt w.halfWidth • WithLp.ofLp u.1) := P.adaptedChart.chart.right_inv ht
  have hlo : P.adaptedChart.chart.symm (extendByZero (Real.sqrt w.halfWidth • WithLp.ofLp u.1)) ∈ P.lowerBox w := by
    refine ⟨hsrc, ?_⟩
    rw [hΦ, sumSq_extendByZero (by have := P.index_add_coindex; omega)]
    have h1 : ∑ j, (Real.sqrt w.halfWidth • WithLp.ofLp u.1) j ^ 2 = w.halfWidth * ‖u.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt w.halfWidth_pos.le, Real.norm_eq_abs, sq_abs]
    rw [h1]
    have : ‖u.1‖ ^ 2 ≤ 1 := by have := mem_closedBall_zero_iff.1 u.2; nlinarith [norm_nonneg u.1]
    nlinarith [w.halfWidth_pos]
  refine ⟨fun _ => hlo, fun hF => ?_⟩
  exfalso
  have hst : MemStableSubspace lam (extendByZero (d := Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (Real.sqrt w.halfWidth • WithLp.ofLp u.1)) :=
    fun i hi => extendByZero_of_le _ hi
  have := P.adaptedChart.eq_add_normalFormQuadratic _ hsrc
  rw [hΦ, normalFormQuadratic_of_memStableSubspace lam hst] at this
  unfold sphereLevel at hF
  have h0 : 0 ≤ ∑ i, (extendByZero (d := Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (Real.sqrt w.halfWidth • WithLp.ofLp u.1)) i ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith [w.halfWidth_pos]

lemma heightFunction_chart_symm_extendByZero_le (u : disk lam) :
    P.slabData.heightFunction (P.adaptedChart.chart.symm (extendByZero (Real.sqrt w.halfWidth • WithLp.ofLp u.1))) ≤ P.slabData.heightFunction P.criticalPoint.toInterior := by
  have ht := P.extendByZero_sqrt_smul_mem_target Lc w u
  have hsrc := P.adaptedChart.chart.map_target ht
  have hst : MemStableSubspace lam (extendByZero (d := Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (Real.sqrt w.halfWidth • WithLp.ofLp u.1)) :=
    fun i hi => extendByZero_of_le _ hi
  have := P.adaptedChart.eq_add_normalFormQuadratic _ hsrc
  rw [P.adaptedChart.chart.right_inv ht, normalFormQuadratic_of_memStableSubspace lam hst] at this
  have h0 : 0 ≤ ∑ i, (extendByZero (d := Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (Real.sqrt w.halfWidth • WithLp.ofLp u.1)) i ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

lemma flowBoxCoordInSublevel_descendingDiscInSublevel_radialShrink (u : disk lam) :
    P.flowBoxCoordInSublevel w ⟨P.descendingDiscInSublevel Lc w (radialShrink (lam := lam) (1 / 2) (by norm_num) u), P.descendingDiscInSublevel_radialShrink_mem_flowBoxInSublevel Lc w u⟩ =
      Real.sqrt w.halfWidth • u.1 := by
  have hcoe := P.descendingDiscInSublevel_radialShrink_coe Lc w u
  have ht := P.extendByZero_sqrt_smul_mem_target Lc w u
  show P.flowBoxCoord w ⟨_, _⟩ = _
  have heq : (⟨((P.descendingDiscInSublevel Lc w (radialShrink (lam := lam) (1 / 2) (by norm_num) u) : ↥(T.toFun ⁻¹' Iic P.regularLevel)) : C.total),
      (P.descendingDiscInSublevel_radialShrink_mem_flowBoxInSublevel Lc w u).1⟩ : ManifoldInterior n C.total) = P.adaptedChart.chart.symm (extendByZero (Real.sqrt w.halfWidth • WithLp.ofLp u.1)) :=
    Subtype.ext hcoe
  rw [heq]
  unfold flowBoxCoord
  rw [if_pos (by have := P.heightFunction_chart_symm_extendByZero_le Lc w u; unfold sphereLevel; linarith [w.halfWidth_pos]), P.adaptedChart.chart.right_inv ht]
  ext j
  simp [stableCoords, extendByZero_castLE]

lemma descendingDiscInSublevel_mapsTo_puncturedDisk :
    MapsTo (P.descendingDiscInSublevel Lc w) (puncturedDisk lam) (P.ascendingPieceInSublevel w)ᶜ := fun u hu h => hu (P.eq_zero_of_mem_ascendingPieceInSublevel Lc w u h)

def shrunkDiscInNeighbourhood : C(disk lam, ↥(P.flowBoxInSublevel w)) :=
  ⟨fun u => ⟨P.descendingDiscInSublevel Lc w (radialShrink (lam := lam) (1 / 2) (by norm_num) u), P.descendingDiscInSublevel_radialShrink_mem_flowBoxInSublevel Lc w u⟩,
    ((P.descendingDiscInSublevel Lc w).continuous.comp (radialShrink (lam := lam) (1 / 2) (by norm_num)).continuous).subtype_mk _⟩

lemma shrunkDiscInNeighbourhood_mapsTo :
    MapsTo (P.shrunkDiscInNeighbourhood Lc w) (puncturedDisk lam) {z | z.1 ∈ (P.ascendingPieceInSublevel w)ᶜ} := fun u hu h =>
  hu (by
    have := P.eq_zero_of_mem_ascendingPieceInSublevel Lc w _ h
    simpa [radialShrink_coe] using this)

omit P Lc w in
lemma abs_one_sub_half_le_one (t : I) : |1 - (t : ℝ) / 2| ≤ 1 := by
  rw [abs_of_nonneg (by linarith [unitInterval.le_one t])]; linarith [unitInterval.nonneg t]

def radialShrinkHomotopy : (ContinuousMap.id (disk lam)).Homotopy (radialShrink (lam := lam) (1 / 2) (by norm_num)) where
  toFun q := ⟨(1 - (q.1 : ℝ) / 2) • q.2.1, smul_mem_disk _ (abs_one_sub_half_le_one q.1) q.2⟩
  continuous_toFun := (((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const _)).smul
    (continuous_subtype_val.comp continuous_snd))).subtype_mk fun q => smul_mem_disk _ (abs_one_sub_half_le_one q.1) q.2
  map_zero_left u := by apply Subtype.ext; simp
  map_one_left u := by apply Subtype.ext; simp only [radialShrink_coe, Set.Icc.coe_one]; norm_num

@[simp] lemma radialShrinkHomotopy_coe (q : I × disk lam) :
    ((radialShrinkHomotopy (lam := lam) q : disk lam) : EuclideanSpace ℝ (Fin lam)) = (1 - (q.1 : ℝ) / 2) • q.2.1 := rfl

omit P Lc w in
lemma radialShrinkHomotopy_mem_puncturedDisk (t : I) (u : disk lam) (hu : u ∈ puncturedDisk lam) : (radialShrinkHomotopy (lam := lam) (t, u)) ∈ puncturedDisk lam := by
  intro h
  have ht : (0 : ℝ) < 1 - (t : ℝ) / 2 := by linarith [unitInterval.le_one t]
  have h' : (1 - (t : ℝ) / 2) • u.1 = 0 := h
  exact hu (by simpa [smul_eq_zero, ht.ne'] using h')

omit P Lc w in
lemma radialShrink_mapsTo_puncturedDisk : MapsTo (radialShrink (lam := lam) (1 / 2) (by norm_num)) (puncturedDisk lam) (puncturedDisk lam) :=
  fun u hu (h : ((1 / 2 : ℝ) • u.1) = 0) => hu (by simpa using h)

lemma descendingDiscInSublevel_comp_radialShrink_mapsTo :
    MapsTo ((P.descendingDiscInSublevel Lc w).comp (radialShrink (lam := lam) (1 / 2) (by norm_num))) (puncturedDisk lam) (P.ascendingPieceInSublevel w)ᶜ :=
  fun _ hu => P.descendingDiscInSublevel_mapsTo_puncturedDisk Lc w (radialShrink_mapsTo_puncturedDisk hu)

def descendingDiscShrinkHomotopy : (P.descendingDiscInSublevel Lc w).Homotopy ((P.descendingDiscInSublevel Lc w).comp (radialShrink (lam := lam) (1 / 2) (by norm_num))) where
  toFun q := P.descendingDiscInSublevel Lc w (radialShrinkHomotopy (lam := lam) q)
  continuous_toFun := (P.descendingDiscInSublevel Lc w).continuous.comp (radialShrinkHomotopy (lam := lam)).continuous
  map_zero_left u := congrArg (P.descendingDiscInSublevel Lc w) ((radialShrinkHomotopy (lam := lam)).apply_zero u)
  map_one_left u := congrArg (P.descendingDiscInSublevel Lc w) ((radialShrinkHomotopy (lam := lam)).apply_one u)

lemma homologyMap_descendingDisc_eq_radialShrink (k : ℕ) :
    relativeSingularHomologyMapOfMapsTo Cat R (P.descendingDiscInSublevel Lc w) (P.descendingDiscInSublevel_mapsTo_puncturedDisk Lc w) k =
      relativeSingularHomologyMapOfMapsTo Cat R ((P.descendingDiscInSublevel Lc w).comp (radialShrink (lam := lam) (1 / 2) (by norm_num)))
        (P.descendingDiscInSublevel_comp_radialShrink_mapsTo Lc w) k := by
  refine relativeSingularHomologyMapOfMapsTo_eq_of_homotopy Cat R _ _ _ _ (P.descendingDiscShrinkHomotopy Lc w) ?_ k
  intro t u hu
  exact P.descendingDiscInSublevel_mapsTo_puncturedDisk Lc w (radialShrinkHomotopy_mem_puncturedDisk t u hu)

def scaleBySqrtHalfWidth : C(disk lam, EuclideanSpace ℝ (Fin lam)) :=
  ⟨fun u => Real.sqrt w.halfWidth • u.1, (continuous_const (y := Real.sqrt w.halfWidth)).smul continuous_subtype_val⟩

@[simp] lemma scaleBySqrtHalfWidth_apply (u : disk lam) : P.scaleBySqrtHalfWidth Lc w u = Real.sqrt w.halfWidth • u.1 := rfl

lemma scaleBySqrtHalfWidth_mapsTo : MapsTo (P.scaleBySqrtHalfWidth Lc w) (puncturedDisk lam) (puncturedSpace lam) :=
  fun u hu (h : Real.sqrt w.halfWidth • u.1 = 0) => hu (by simpa [smul_eq_zero, (Real.sqrt_pos.2 w.halfWidth_pos).ne'] using h)

omit P Lc w in
lemma diskInclusion_mapsTo_puncturedSpace : MapsTo (diskInclusion lam) (puncturedDisk lam) (puncturedSpace lam) := fun _ hu => hu

lemma homologyMap_scaleBySqrtHalfWidth_eq_diskInclusion (k : ℕ) :
    relativeSingularHomologyMapOfMapsTo Cat R (P.scaleBySqrtHalfWidth Lc w) (P.scaleBySqrtHalfWidth_mapsTo Lc w) k =
      relativeSingularHomologyMapOfMapsTo Cat R (diskInclusion lam) diskInclusion_mapsTo_puncturedSpace k := by
  refine relativeSingularHomologyMapOfMapsTo_eq_of_homotopy Cat R _ _ _ _
    { toFun := fun q => ((1 - (q.1 : ℝ)) * Real.sqrt w.halfWidth + q.1) • q.2.1
      continuous_toFun := (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
        (continuous_subtype_val.comp continuous_fst)).smul (continuous_subtype_val.comp continuous_snd)
      map_zero_left := fun u => by simp [scaleBySqrtHalfWidth]
      map_one_left := fun u => by simp [diskInclusion] } ?_ k
  intro t u hu h
  have hpos : 0 < (1 - (t : ℝ)) * Real.sqrt w.halfWidth + t := by
    rcases eq_or_lt_of_le (unitInterval.le_one t) with h1 | h1
    · rw [h1]; norm_num
    · have := Real.sqrt_pos.2 w.halfWidth_pos; nlinarith [unitInterval.nonneg t]
  have h' : ((1 - (t : ℝ)) * Real.sqrt w.halfWidth + t) • u.1 = 0 := h
  exact hu (by simpa [smul_eq_zero, hpos.ne'] using h')

def homologyBoundaryToPunctured (k : ℕ) : relativeSingularHomologyDisk Cat R lam k ⟶ relativeSingularHomology Cat R (subspaceInclusion (TopCat.of (disk lam)) (puncturedDisk lam)) k :=
  relativeSingularHomologyMap Cat R (subspaceInclusion (TopCat.of (disk lam)) (diskBoundary lam)) (subspaceInclusion (TopCat.of (disk lam)) (puncturedDisk lam))
    (subspaceInclusionOfSubset (X := TopCat.of (disk lam)) (diskBoundary_subset_puncturedDisk lam)) (𝟙 _) (by rfl) k

lemma descendingDiscClass_comp_eq_homologyBoundaryToPunctured_comp (ha : Lc.value < T.toFun P.criticalPoint.1) (k : ℕ) :
    CategoryStruct.comp (P.descendingDiscClass Lc w Cat R k)
      (relativeSingularHomologyMap Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic P.regularLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic Lc.value)))
        (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic P.regularLevel)) (P.ascendingPieceInSublevel w)ᶜ)
        (subspaceInclusionOfSubset (X := TopCat.of ↥(T.toFun ⁻¹' Iic P.regularLevel)) (P.sublevel_subset_compl_ascendingPieceInSublevel w ha)) (𝟙 _) (by rfl) k) =
      CategoryStruct.comp (homologyBoundaryToPunctured Cat R k) (relativeSingularHomologyMapOfMapsTo Cat R (P.descendingDiscInSublevel Lc w) (P.descendingDiscInSublevel_mapsTo_puncturedDisk Lc w) k) := by
  rw [descendingDiscClass, homologyBoundaryToPunctured, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp, relativeSingularHomologyMap_comp] <;> rfl

def shrunkDiscFlowBoxHomologyMap (k : ℕ) :
    relativeSingularHomology Cat R (subspaceInclusion (TopCat.of (disk lam)) (puncturedDisk lam)) k ⟶
      relativeSingularHomology Cat R (interInclusionRight (X := TopCat.of ↥(T.toFun ⁻¹' Iic P.regularLevel)) (P.ascendingPieceInSublevel w)ᶜ (P.flowBoxInSublevel w)) k :=
  relativeSingularHomologyMap Cat R _ _
    (TopCat.ofHom ⟨fun u => ⟨(P.shrunkDiscInNeighbourhood Lc w u.1).1, P.shrunkDiscInNeighbourhood_mapsTo Lc w u.2, (P.shrunkDiscInNeighbourhood Lc w u.1).2⟩,
      ((continuous_subtype_val.comp ((P.shrunkDiscInNeighbourhood Lc w).continuous.comp continuous_subtype_val))).subtype_mk _⟩)
    (TopCat.ofHom (P.shrunkDiscInNeighbourhood Lc w)) (by rfl) k

lemma homologyMap_radialShrink_eq_comp_flowBoxExcision (k : ℕ) :
    relativeSingularHomologyMapOfMapsTo Cat R ((P.descendingDiscInSublevel Lc w).comp (radialShrink (lam := lam) (1 / 2) (by norm_num)))
        (P.descendingDiscInSublevel_comp_radialShrink_mapsTo Lc w) k =
      CategoryStruct.comp (P.shrunkDiscFlowBoxHomologyMap Lc w Cat R k) (P.flowBoxExcision w Cat R k).hom := by
  rw [flowBoxExcision, excisionIso_hom, shrunkDiscFlowBoxHomologyMap, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp]
  · exact relativeSingularHomologyMap_congr Cat R _ _ (by apply TopCat.ext; intro u; rfl) (by apply TopCat.ext; intro u; rfl) _ _ k
  · rfl

lemma shrunkDisc_comp_flowBoxPair_eq_scaleMap (k : ℕ) :
    CategoryStruct.comp (P.shrunkDiscFlowBoxHomologyMap Lc w Cat R k) (P.flowBoxCoordHomologyMap w Cat R k) =
      relativeSingularHomologyMapOfMapsTo Cat R (P.scaleBySqrtHalfWidth Lc w) (P.scaleBySqrtHalfWidth_mapsTo Lc w) k := by
  rw [flowBoxCoordHomologyMap, shrunkDiscFlowBoxHomologyMap, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp]
  · refine relativeSingularHomologyMap_congr Cat R _ _ ?_ ?_ _ _ k
    · apply TopCat.ext; intro u; apply Subtype.ext; exact P.flowBoxCoordInSublevel_descendingDiscInSublevel_radialShrink Lc w u.1
    · apply TopCat.ext; intro u; exact P.flowBoxCoordInSublevel_descendingDiscInSublevel_radialShrink Lc w u
  · rfl

omit P Lc w in
lemma homologyBoundaryToPunctured_comp_diskInclusion (k : ℕ) :
    CategoryStruct.comp (homologyBoundaryToPunctured Cat R k) (relativeSingularHomologyMapOfMapsTo Cat R (diskInclusion lam) (diskInclusion_mapsTo_puncturedSpace (lam := lam)) k) =
      diskToLocalHomology Cat R lam k := by
  rw [diskToLocalHomology, homologyBoundaryToPunctured, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp] <;> rfl

theorem descendingDiscClass_comp_coefficient_self (ha : Lc.value < T.toFun P.criticalPoint.1) (k : ℕ) :
    CategoryStruct.comp (P.descendingDiscClass Lc w Cat R k) (P.coefficientMap w Cat R ha k) = diskToLocalHomology Cat R lam k := by
  unfold coefficientMap
  rw [← Category.assoc, P.descendingDiscClass_comp_eq_homologyBoundaryToPunctured_comp Lc w Cat R ha k, Category.assoc, P.homologyMap_descendingDisc_eq_radialShrink Lc w Cat R k, P.homologyMap_radialShrink_eq_comp_flowBoxExcision Lc w Cat R k,
    Category.assoc, Iso.hom_inv_id_assoc, P.shrunkDisc_comp_flowBoxPair_eq_scaleMap Lc w Cat R k, P.homologyMap_scaleBySqrtHalfWidth_eq_diskInclusion Lc w Cat R k, homologyBoundaryToPunctured_comp_diskInclusion]

end

end NondegenerateHeightFunction.CocoreData

variable {n : ℕ} {C : ManifoldTriad.{0} n} {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {lam0 : ℕ}
  (D : IndexWindowData T ξ lam0) (L : D.toDiscFamily.CollarLevel) (wd : ∀ p : T.CriticalPointOfIndex lam0, D.toDiscFamily.BandWidth L.value p)

namespace IndexWindowData

theorem tendsto_flow_descendingDisc (p' : T.CriticalPointOfIndex lam0) {u : EuclideanSpace ℝ (Fin lam0)} (hu : ‖u‖ ≤ 1) :
    Tendsto (fun t => D.gradientSlabData.cutoffFlow t ((D.unstableAdaptedChart p').descendingDisc (D.eq_negativeIndex_secondDeriv p') (wd p').width_pos (wd p').sumSq_le_subset_target L.value u)) atTop (𝓝 p'.toInterior) := by
  by_cases h : ‖u‖ ≤ 1 / 2
  · rw [(D.unstableAdaptedChart p').descendingDisc_of_norm_le (D.eq_negativeIndex_secondDeriv p') (wd p').width_pos (wd p').sumSq_le_subset_target h]
    exact (D.unstableAdaptedChart p').tendsto_flow_descendingCellOfRescaledCoords (D.eq_negativeIndex_secondDeriv p') (wd p').width_pos (wd p').sumSq_le_subset_target (by rw [norm_smul, Real.norm_two]; linarith)
  · rw [(D.unstableAdaptedChart p').descendingDisc_of_lt_norm (D.eq_negativeIndex_secondDeriv p') (wd p').width_pos (wd p').sumSq_le_subset_target (not_le.1 h)]
    have hu0 : u ≠ 0 := by rintro rfl; simp at h
    have h1 : ‖‖u‖⁻¹ • u‖ ≤ 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
    have ht := (D.unstableAdaptedChart p').tendsto_flow_descendingCellOfRescaledCoords (D.eq_negativeIndex_secondDeriv p') (wd p').width_pos (wd p').sumSq_le_subset_target h1
    simp_rw [← D.gradientSlabData.cutoffFlow_add]
    exact ht.comp (tendsto_atTop_add_const_right _ _ tendsto_id)

lemma heightFunction_descendingDisc_lt (p' : T.CriticalPointOfIndex lam0) {u : EuclideanSpace ℝ (Fin lam0)} (_hu : ‖u‖ ≤ 1) (hu0 : u ≠ 0) :
    D.gradientSlabData.heightFunction ((D.unstableAdaptedChart p').descendingDisc (D.eq_negativeIndex_secondDeriv p') (wd p').width_pos (wd p').sumSq_le_subset_target L.value u) < D.gradientSlabData.heightFunction p'.toInterior := by
  set P := (D.unstableAdaptedChart p').toCriticalPassageData (D.eq_negativeIndex_secondDeriv p') (wd p').width_pos (wd p').sumSq_le_subset_target
  by_cases h : ‖u‖ ≤ 1 / 2
  · rw [(D.unstableAdaptedChart p').descendingDisc_of_norm_le (D.eq_negativeIndex_secondDeriv p') (wd p').width_pos (wd p').sumSq_le_subset_target h]
    have h2u : ‖(2 : ℝ) • u‖ ≤ 1 := by rw [norm_smul, Real.norm_two]; linarith
    rw [P.apply_descendingCellOfRescaledCoords h2u]
    have : 0 < ‖(2 : ℝ) • u‖ := norm_pos_iff.2 (smul_ne_zero two_ne_zero hu0)
    have : 0 < (wd p').width * ‖(2 : ℝ) • u‖ ^ 2 := mul_pos (wd p').width_pos (pow_pos this 2)
    linarith
  · rw [(D.unstableAdaptedChart p').descendingDisc_of_lt_norm (D.eq_negativeIndex_secondDeriv p') (wd p').width_pos (wd p').sumSq_le_subset_target (not_le.1 h)]
    have h1 : ‖‖u‖⁻¹ • u‖ ≤ 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
    have h1' : ‖‖u‖⁻¹ • u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
    set x := P.descendingCellOfRescaledCoords (‖u‖⁻¹ • u)
    have hFx : D.gradientSlabData.heightFunction x = D.gradientSlabData.heightFunction p'.toInterior - (wd p').width := by rw [P.apply_descendingCellOfRescaledCoords h1, h1']; ring
    have hxSat : x ∈ D.gradientSlabData.orbitsMeetingLevel L.value :=
      (D.unstableAdaptedChart p').descendingCellOfRescaledCoords_mem_saturation (D.eq_negativeIndex_secondDeriv p') (wd p').width_pos (wd p').sumSq_le_subset_target (L.criticalPointAboveLevel p') h1 (by
        rw [← norm_ne_zero_iff, h1']; exact one_ne_zero)
    have hτ : D.gradientSlabData.crossingTime L.value x < 0 := GradientSlabData.crossingTime_neg_of_lt hxSat (by rw [hFx]; exact (wd p').collarLevel_lt_sub_width)
    have hs : (2 * ‖u‖ - 1) * D.gradientSlabData.crossingTime L.value x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [not_le.1 h]) hτ.le
    calc D.gradientSlabData.heightFunction (D.gradientSlabData.cutoffFlow ((2 * ‖u‖ - 1) * D.gradientSlabData.crossingTime L.value x) x) ≤ D.gradientSlabData.heightFunction x := D.gradientSlabData.heightFunction_flow_le_heightFunction hs
      _ < D.gradientSlabData.heightFunction p'.toInterior := by rw [hFx]; linarith [(wd p').width_pos]

lemma eq_or_mem_orbitsMeetingLevel_of_mem_ascendingPiece {p : T.CriticalPointOfIndex lam0} {a : ℝ} (w : D.toDiscFamily.BandWidth a p) {z : ManifoldInterior n C.total} (hz : z ∈ D.ascendingPiece p w.width) :
    z = p.toInterior ∨ z ∈ D.gradientSlabData.orbitsMeetingLevel D.upperLevel := by
  rcases hz with hz | hz
  · by_cases hzp : z = p.toInterior
    · exact Or.inl hzp
    · refine Or.inr ((D.criticalPointBelowLevel p).mem_orbitsMeetingLevel_of_backward_limit z ?_ hzp)
      have h22 : sumSq ((D.unstableAdaptedChart p).chart z) ≤ w.width := hz.2.2
      exact (D.unstableAdaptedChart p).tendsto_flow_backward_of_memUnstableSubspace hz.1 hz.2.1 fun r hr =>
        D.smul_mem_chart_target_of_sumSq_le p w (by linarith [h22, w.width_pos]) r hr
  · obtain ⟨σ, hσ, t, -, rfl⟩ := (D.mem_unstableSphereFlowOut_iff p w).1 hz
    exact Or.inr ((D.gradientSlabData.flow_mem_orbitsMeetingLevel_iff t).2 (D.unstableSphere_subset_orbitsMeetingWindowLevel p w hσ))

lemma not_mem_orbitsMeetingLevel_of_tendsto {z q : ManifoldInterior n C.total} (hq : D.gradientSlabData.heightFunction q < D.upperLevel) (ht : Tendsto (fun t => D.gradientSlabData.cutoffFlow t z) atTop (𝓝 q)) :
    z ∉ D.gradientSlabData.orbitsMeetingLevel D.upperLevel := by
  rintro ⟨t₀, ht₀⟩
  have hlim : Tendsto (fun t => D.gradientSlabData.heightFunction (D.gradientSlabData.cutoffFlow t z)) atTop (𝓝 (D.gradientSlabData.heightFunction q)) := (D.gradientSlabData.contMDiff_heightFunction.continuous.tendsto q).comp ht
  have hle : D.gradientSlabData.heightFunction (D.gradientSlabData.cutoffFlow t₀ z) ≤ D.gradientSlabData.heightFunction q := (D.gradientSlabData.monotone_heightFunction_flow z).ge_of_tendsto hlim t₀
  linarith

theorem eq_and_eq_zero_of_descendingDisc_mem_ascendingPiece {p p' : T.CriticalPointOfIndex lam0} {a : ℝ} (w : D.toDiscFamily.BandWidth a p) {u : EuclideanSpace ℝ (Fin lam0)}
    (hu : ‖u‖ ≤ 1) (hA : (D.unstableAdaptedChart p').descendingDisc (D.eq_negativeIndex_secondDeriv p') (wd p').width_pos (wd p').sumSq_le_subset_target L.value u ∈ D.ascendingPiece p w.width) : p' = p ∧ u = 0 := by
  have ht := D.tendsto_flow_descendingDisc L wd p' hu
  have hq : D.gradientSlabData.heightFunction p'.toInterior < D.upperLevel := by rw [D.heightFunction_toInterior_eq]; exact D.toFun_lt_upperLevel_of_index_eq p'.mem_criticalSet p'.index_eq
  rcases D.eq_or_mem_orbitsMeetingLevel_of_mem_ascendingPiece w hA with h | h
  · rw [h] at ht
    have hconst : ∀ t, D.gradientSlabData.cutoffFlow t p.toInterior = p.toInterior := fun t => D.gradientSlabData.flow_eq_self_of_isCriticalPoint (D.criticalPointBelowLevel p).isCriticalPoint t
    have hpp : p.toInterior = p'.toInterior := tendsto_nhds_unique (tendsto_const_nhds.congr fun t => (hconst t).symm) ht
    have hpp' : p' = p := Subtype.ext (congrArg Subtype.val hpp : p.toInterior.1 = p'.toInterior.1).symm
    subst hpp'
    refine ⟨rfl, ?_⟩
    by_contra hu0
    have hlt := D.heightFunction_descendingDisc_lt L wd p' hu hu0
    rw [h] at hlt
    exact lt_irrefl _ hlt
  · exact absurd h (D.not_mem_orbitsMeetingLevel_of_tendsto hq ht)

section

open CategoryTheory CategoryTheory.Limits ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology

variable (Cat : Type*) [Category Cat] [Abelian Cat] [HasCoproducts.{0} Cat] (R : Cat)

def descendingDiscInSublevel (p' : T.CriticalPointOfIndex lam0) : C(disk lam0, ↥(T.toFun ⁻¹' Iic D.upperLevel)) := (wd p').discInSublevel D.upperLevel (wd p').add_width_le_topLevel

lemma descendingDiscInSublevel_mapsTo (p' : T.CriticalPointOfIndex lam0) :
    MapsTo (D.descendingDiscInSublevel L wd p') (diskBoundary lam0) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic L.value)) :=
  (wd p').discInSublevel_mapsTo D.upperLevel (wd p').add_width_le_topLevel le_rfl

lemma descendingDiscInSublevel_apply_coe (p' : T.CriticalPointOfIndex lam0) (u : disk lam0) :
    ((D.descendingDiscInSublevel L wd p' u : ↥(T.toFun ⁻¹' Iic D.upperLevel)) : C.total) = ((D.unstableAdaptedChart p').descendingDisc (D.eq_negativeIndex_secondDeriv p') (wd p').width_pos (wd p').sumSq_le_subset_target L.value u.1).1 := rfl

lemma descendingDiscInSublevel_not_mem_ascendingPiece {p p' : T.CriticalPointOfIndex lam0} (hp : p' ≠ p) (u : disk lam0) : D.descendingDiscInSublevel L wd p' u ∉ D.ascendingPieceInSublevel p (wd p) := by
  rintro ⟨h, hA⟩
  have heq : (⟨(D.descendingDiscInSublevel L wd p' u).1, h⟩ : ManifoldInterior n C.total) = (D.unstableAdaptedChart p').descendingDisc (D.eq_negativeIndex_secondDeriv p') (wd p').width_pos (wd p').sumSq_le_subset_target L.value u.1 :=
    Subtype.ext rfl
  rw [heq] at hA
  exact hp (D.eq_and_eq_zero_of_descendingDisc_mem_ascendingPiece L wd (wd p) (mem_closedBall_zero_iff.1 u.2) hA).1

def descendingDiscClass (p' : T.CriticalPointOfIndex lam0) (k : ℕ) :
    relativeSingularHomologyDisk Cat R lam0 k ⟶ relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic L.value))) k :=
  relativeSingularHomologyMapOfMapsTo Cat R (D.descendingDiscInSublevel L wd p') (D.descendingDiscInSublevel_mapsTo L wd p') k

theorem descendingDiscClass_comp_coefficient_of_ne {p p' : T.CriticalPointOfIndex lam0} (hp : p' ≠ p) (ha : L.value < T.toFun p.1) (k : ℕ) :
    CategoryStruct.comp (D.descendingDiscClass L wd Cat R p' k) (D.coefficient p (wd p) Cat R ha k) = 0 := by
  unfold descendingDiscClass coefficient NondegenerateHeightFunction.CocoreData.coefficientMap
  rw [relativeSingularHomologyMapOfMapsTo, ← Category.assoc, relativeSingularHomologyMap_comp]
  have hfac : relativeSingularHomologyMap Cat R (pairInclusion (disk lam0) (diskBoundary lam0)) (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (D.ascendingPieceInSublevel p (wd p))ᶜ)
      (restrictMapsToHom (D.descendingDiscInSublevel L wd p') (D.descendingDiscInSublevel_mapsTo L wd p') ≫
        subspaceInclusionOfSubset (X := TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (D.sublevel_subset_compl_ascendingPieceInSublevel p (wd p) ha))
      (TopCat.ofHom (D.descendingDiscInSublevel L wd p') ≫ 𝟙 _) (by rfl) k =
      CategoryStruct.comp
        (relativeSingularHomologyMap Cat R (pairInclusion (disk lam0) (diskBoundary lam0)) (𝟙 (TopCat.of (disk lam0))) (pairInclusion (disk lam0) (diskBoundary lam0))
          (𝟙 _) (by rfl) k)
        (relativeSingularHomologyMap Cat R (𝟙 (TopCat.of (disk lam0))) (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (D.ascendingPieceInSublevel p (wd p))ᶜ)
          (TopCat.ofHom ⟨fun u => ⟨D.descendingDiscInSublevel L wd p' u, D.descendingDiscInSublevel_not_mem_ascendingPiece L wd hp u⟩, (D.descendingDiscInSublevel L wd p').continuous.subtype_mk _⟩)
          (TopCat.ofHom (D.descendingDiscInSublevel L wd p')) (by rfl) k) := by
    rw [relativeSingularHomologyMap_comp] <;> rfl
  rw [hfac]
  have h0 : IsZero (relativeSingularHomology Cat R (𝟙 (TopCat.of (disk lam0))) k) := ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy.isZero_relativeSingularHomology_id Cat R _ k
  rw [h0.eq_of_src (relativeSingularHomologyMap Cat R (𝟙 (TopCat.of (disk lam0))) _ _ _ _ k) 0, comp_zero, zero_comp]
  rfl

end

section

open CategoryTheory CategoryTheory.Limits ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology

variable (Cat : Type*) [Category Cat] [Abelian Cat] [HasCoproducts.{0} Cat] (R : Cat) (p : T.CriticalPointOfIndex lam0)

theorem descendingDiscClass_comp_coefficient_self (ha : L.value < T.toFun p.1) (k : ℕ) :
    CategoryStruct.comp (D.descendingDiscClass L wd Cat R p k) (D.coefficient p (wd p) Cat R ha k) = diskToLocalHomology Cat R lam0 k :=
  (D.cocorePoint p).descendingDiscClass_comp_coefficient_self (L.toCollarLevel p) (wd p).toCocorePointWidth Cat R ha k

end

end IndexWindowData

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
