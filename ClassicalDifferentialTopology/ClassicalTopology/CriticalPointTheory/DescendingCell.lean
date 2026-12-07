import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.CriticalPassageData
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.ModelHandleRetraction

open scoped Topology Manifold
open Set Filter Metric Function Module
open ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow (sublevelSet mem_sublevelSet)

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

section

variable {d k : ℕ}

lemma map_castLEEmb_univ (hk : k ≤ d) :
    (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hk)
      = Finset.univ.filter fun i : Fin d => (i : ℕ) < k := by
  ext i
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨j, rfl⟩; exact j.isLt
  · intro hi; exact ⟨⟨i, hi⟩, Fin.ext rfl⟩

lemma sum_sq_castLE_eq_sumSqBelow (hk : k ≤ d) (y : Fin d → ℝ) :
    ∑ j : Fin k, y (Fin.castLE hk j) ^ 2 = sumSqBelow k y := by
  rw [sumSqBelow, ← Finset.sum_filter, ← map_castLEEmb_univ hk, Finset.sum_map]
  rfl

def extendByZero (u : Fin k → ℝ) : Fin d → ℝ := fun i => if h : (i : ℕ) < k then u ⟨i, h⟩ else 0

@[simp] lemma extendByZero_castLE (hk : k ≤ d) (u : Fin k → ℝ) (j : Fin k) :
    extendByZero (d := d) u (Fin.castLE hk j) = u j := by
  simp [extendByZero, j.isLt]

lemma extendByZero_of_le (u : Fin k → ℝ) {i : Fin d} (hi : k ≤ (i : ℕ)) :
    extendByZero u i = 0 := by
  simp [extendByZero, not_lt.2 hi]

lemma sumSqBelow_extendByZero (hk : k ≤ d) (u : Fin k → ℝ) :
    sumSqBelow k (extendByZero (d := d) u) = ∑ j, u j ^ 2 := by
  rw [← sum_sq_castLE_eq_sumSqBelow hk]; simp [extendByZero_castLE hk]

lemma sumSqFrom_extendByZero (u : Fin k → ℝ) : sumSqFrom k (extendByZero (d := d) u) = 0 := by
  unfold sumSqFrom
  exact Finset.sum_eq_zero fun i _ => by
    split_ifs with hi
    · rfl
    · rw [extendByZero_of_le u (not_lt.1 hi)]; ring

lemma sumSq_eq_sumSqBelow_add_sumSqFrom (k : ℕ) (y : Fin d → ℝ) : sumSq y = sumSqBelow k y + sumSqFrom k y := by
  rw [sumSqBelow_add_sumSqFrom]; rfl

lemma sumSq_extendByZero (hk : k ≤ d) (u : Fin k → ℝ) :
    sumSq (extendByZero (d := d) u) = ∑ j, u j ^ 2 := by
  rw [sumSq_eq_sumSqBelow_add_sumSqFrom k, sumSqBelow_extendByZero hk, sumSqFrom_extendByZero, add_zero]

lemma extendByZero_mem_descendingCell (hk : k ≤ d) (u : Fin k → ℝ) {ε : ℝ} (hu : ∑ j, u j ^ 2 ≤ ε) :
    extendByZero (d := d) u ∈ descendingCell k ε :=
  ⟨fun _ hi => extendByZero_of_le u hi, by rwa [sumSqBelow_extendByZero hk]⟩

lemma extendByZero_comp_castLE (hk : k ≤ d) {y : Fin d → ℝ}
    (hy : ∀ i : Fin d, k ≤ (i : ℕ) → y i = 0) :
    extendByZero (fun j => y (Fin.castLE hk j)) = y := by
  funext i
  by_cases hi : (i : ℕ) < k
  · simp only [extendByZero, hi, dif_pos]; rfl
  · rw [extendByZero_of_le _ (not_lt.1 hi), hy i (not_lt.1 hi)]

lemma continuous_extendByZero : Continuous (extendByZero (d := d) (k := k)) :=
  continuous_pi fun i => by
    by_cases hi : (i : ℕ) < k
    · simp only [extendByZero, hi, dif_pos]; exact continuous_apply _
    · simp only [extendByZero, hi, dif_neg, not_false_eq_true]; exact continuous_const

lemma continuous_restrict_castLE (hk : k ≤ d) :
    Continuous fun y : Fin d → ℝ => fun j : Fin k => y (Fin.castLE hk j) :=
  continuous_pi fun _ => continuous_apply _

lemma descendingCell_subset_setOf_sumSq_le {ε : ℝ} (hε : 0 ≤ ε) :
    descendingCell k ε ⊆ {y : Fin d → ℝ | sumSq y ≤ 2 * ε} := by
  intro y hy
  rw [mem_setOf_eq, sumSq_eq_sumSqBelow_add_sumSqFrom k, (sumSqFrom_eq_zero_iff k y).2 hy.1, add_zero]
  linarith [hy.2]

lemma isCompact_descendingCell (k : ℕ) (ε : ℝ) : IsCompact (descendingCell (d := d) k ε) := by
  rcases lt_or_ge ε 0 with hε | hε
  · have : descendingCell (d := d) k ε = ∅ := eq_empty_of_forall_notMem fun y hy =>
      (lt_irrefl _ ((hy.2.trans_lt hε).trans_le (sumSqBelow_nonneg k y)))
    rw [this]; exact isCompact_empty
  · exact (isCompact_setOf_sumSq_le _).of_isClosed_subset (isClosed_descendingCell k ε)
      (descendingCell_subset_setOf_sumSq_le hε)

end

namespace CriticalPassageData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {f : M → ℝ} {p : M} {ε : ℝ} (D : CriticalPassageData I f p ε)

def descendingCellSet : Set M := D.chart.symm '' descendingCell D.index ε

lemma descendingCell_subset_chart_target : descendingCell D.index ε ⊆ D.chart.target :=
  (descendingCell_subset_setOf_sumSq_le D.size_pos.le).trans D.sumSq_le_subset_target

lemma descendingCell_subset_chart_source : D.descendingCellSet ⊆ D.chart.source := by
  rintro _ ⟨y, hy, rfl⟩; exact D.chart.map_target (D.descendingCell_subset_chart_target hy)

lemma mem_descendingCell_iff {x : M} : x ∈ D.descendingCellSet ↔ x ∈ D.chart.source ∧ D.chart x ∈ descendingCell D.index ε := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyt := D.descendingCell_subset_chart_target hy
    exact ⟨D.chart.map_target hyt, by rwa [D.chart.right_inv hyt]⟩
  · rintro ⟨hx, hc⟩
    exact ⟨D.chart x, hc, D.chart.left_inv hx⟩

lemma isCompact_descendingCellSet : IsCompact D.descendingCellSet :=
  (isCompact_descendingCell D.index ε).image_of_continuousOn (D.chart.continuousOn_symm.mono D.descendingCell_subset_chart_target)

lemma isClosed_descendingCell [T2Space M] : IsClosed D.descendingCellSet := D.isCompact_descendingCellSet.isClosed

lemma apply_eq_sub_sumSqBelow_of_mem_descendingCell {x : M} (hx : x ∈ D.descendingCellSet) : f x = f p - sumSqBelow D.index (D.chart x) := by
  obtain ⟨hxs, hc⟩ := D.mem_descendingCell_iff.1 hx
  rw [D.eq_normalForm x hxs, (sumSqFrom_eq_zero_iff D.index _).2 hc.1, add_zero]

lemma mem_sublevelSet_iff_sumSqBelow_eq {x : M} (hx : x ∈ D.descendingCellSet) :
    x ∈ sublevelSet f (f p - ε) ↔ sumSqBelow D.index (D.chart x) = ε := by
  rw [mem_sublevelSet, D.apply_eq_sub_sumSqBelow_of_mem_descendingCell hx]
  have := (D.mem_descendingCell_iff.1 hx).2.2
  constructor
  · intro h; linarith
  · intro h; linarith

lemma sum_sq_sqrt_smul_eq_mul_norm_sq (v : EuclideanSpace ℝ (Fin D.index)) :
    ∑ j, (Real.sqrt ε • WithLp.ofLp v) j ^ 2 = ε * ‖v‖ ^ 2 := by
  rw [← sumSq_ofLp, sumSq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt D.size_pos.le]

variable [FiniteDimensional ℝ E]

lemma index_le_finrank : D.index ≤ finrank ℝ E := by
  rw [D.index_eq, negativeIndex_secondDeriv]; exact negativeIndex_le_finrank _

def descendingCellRescaledCoords (x : M) : EuclideanSpace ℝ (Fin D.index) :=
  (Real.sqrt ε)⁻¹ • WithLp.toLp 2 fun j : Fin D.index => D.chart x (Fin.castLE D.index_le_finrank j)

def descendingCellOfRescaledCoords (v : EuclideanSpace ℝ (Fin D.index)) : M :=
  D.chart.symm (extendByZero (Real.sqrt ε • WithLp.ofLp v))

lemma norm_descendingCellRescaledCoords_sq (x : M) : ‖D.descendingCellRescaledCoords x‖ ^ 2 = sumSqBelow D.index (D.chart x) / ε := by
  rw [descendingCellRescaledCoords, norm_smul, mul_pow, norm_toLp_sq_eq_sumSq, norm_inv, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg ε), inv_pow, Real.sq_sqrt D.size_pos.le, div_eq_inv_mul, sumSq,
    sum_sq_castLE_eq_sumSqBelow]

lemma norm_descendingCellRescaledCoords_le_one_iff (x : M) : ‖D.descendingCellRescaledCoords x‖ ≤ 1 ↔ sumSqBelow D.index (D.chart x) ≤ ε := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), D.norm_descendingCellRescaledCoords_sq, div_le_one D.size_pos]

lemma norm_descendingCellRescaledCoords_eq_one_iff (x : M) : ‖D.descendingCellRescaledCoords x‖ = 1 ↔ sumSqBelow D.index (D.chart x) = ε := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, D.norm_descendingCellRescaledCoords_sq,
    div_eq_one_iff_eq D.size_pos.ne']

lemma extendByZero_sqrt_smul_mem_descendingCell_of_norm_le_one {v : EuclideanSpace ℝ (Fin D.index)} (hv : ‖v‖ ≤ 1) :
    extendByZero (d := finrank ℝ E) (Real.sqrt ε • WithLp.ofLp v) ∈ descendingCell D.index ε := by
  refine extendByZero_mem_descendingCell D.index_le_finrank _ ?_
  rw [D.sum_sq_sqrt_smul_eq_mul_norm_sq]
  calc ε * ‖v‖ ^ 2 ≤ ε * 1 := by gcongr; exacts [D.size_pos.le, pow_le_one₀ (norm_nonneg v) hv]
    _ = ε := mul_one ε

lemma descendingCellOfRescaledCoords_mem_descendingCell {v : EuclideanSpace ℝ (Fin D.index)} (hv : ‖v‖ ≤ 1) :
    D.descendingCellOfRescaledCoords v ∈ D.descendingCellSet :=
  ⟨_, D.extendByZero_sqrt_smul_mem_descendingCell_of_norm_le_one hv, rfl⟩

lemma descendingCellOfRescaledCoords_descendingCellRescaledCoords {x : M} (hx : x ∈ D.descendingCellSet) : D.descendingCellOfRescaledCoords (D.descendingCellRescaledCoords x) = x := by
  obtain ⟨hxs, hc⟩ := D.mem_descendingCell_iff.1 hx
  rw [descendingCellRescaledCoords, descendingCellOfRescaledCoords, WithLp.ofLp_smul, WithLp.ofLp_toLp, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.2 D.size_pos).ne', one_smul, extendByZero_comp_castLE D.index_le_finrank hc.1,
    D.chart.left_inv hxs]

lemma descendingCellRescaledCoords_descendingCellOfRescaledCoords {v : EuclideanSpace ℝ (Fin D.index)} (hv : ‖v‖ ≤ 1) :
    D.descendingCellRescaledCoords (D.descendingCellOfRescaledCoords v) = v := by
  have ht := D.descendingCell_subset_chart_target (D.extendByZero_sqrt_smul_mem_descendingCell_of_norm_le_one hv)
  rw [descendingCellRescaledCoords, descendingCellOfRescaledCoords, D.chart.right_inv ht]
  have : (fun j : Fin D.index => extendByZero (d := finrank ℝ E) (Real.sqrt ε • WithLp.ofLp v)
      (Fin.castLE D.index_le_finrank j)) = Real.sqrt ε • WithLp.ofLp v :=
    funext fun j => extendByZero_castLE D.index_le_finrank _ j
  rw [this, WithLp.toLp_smul, WithLp.toLp_ofLp, smul_smul,
    inv_mul_cancel₀ (Real.sqrt_pos.2 D.size_pos).ne', one_smul]

lemma continuousOn_descendingCellRescaledCoords : ContinuousOn D.descendingCellRescaledCoords D.chart.source :=
  (((PiLp.continuous_toLp 2 _).comp (continuous_restrict_castLE D.index_le_finrank)).comp_continuousOn
    D.chart.continuousOn).const_smul (Real.sqrt ε)⁻¹

lemma continuousOn_descendingCellOfRescaledCoords : ContinuousOn D.descendingCellOfRescaledCoords (closedBall 0 1) :=
  D.chart.continuousOn_symm.comp
    (continuous_extendByZero.comp
      ((PiLp.continuous_ofLp 2 _).const_smul (Real.sqrt ε))).continuousOn
    fun _ hv => D.descendingCell_subset_chart_target
      (D.extendByZero_sqrt_smul_mem_descendingCell_of_norm_le_one (mem_closedBall_zero_iff.1 hv))

def descendingCellHomeomorphClosedBall : D.descendingCellSet ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin D.index)) 1 :=
  Set.homeomorphOfInverseOn D.descendingCellRescaledCoords D.descendingCellOfRescaledCoords
    (fun x hx => mem_closedBall_zero_iff.2 <| (D.norm_descendingCellRescaledCoords_le_one_iff x).2
      (D.mem_descendingCell_iff.1 hx).2.2)
    (fun _ hv => D.descendingCellOfRescaledCoords_mem_descendingCell (mem_closedBall_zero_iff.1 hv))
    (fun _ hx => D.descendingCellOfRescaledCoords_descendingCellRescaledCoords hx)
    (fun _ hv => D.descendingCellRescaledCoords_descendingCellOfRescaledCoords (mem_closedBall_zero_iff.1 hv))
    (D.continuousOn_descendingCellRescaledCoords.mono D.descendingCell_subset_chart_source)
    D.continuousOn_descendingCellOfRescaledCoords

@[simp] lemma descendingCellHomeomorphClosedBall_coe (x : D.descendingCellSet) :
    ((D.descendingCellHomeomorphClosedBall x : closedBall (0 : EuclideanSpace ℝ (Fin D.index)) 1) :
      EuclideanSpace ℝ (Fin D.index)) = D.descendingCellRescaledCoords x := rfl

@[simp] lemma descendingCellHomeomorphClosedBall_symm_coe (v : closedBall (0 : EuclideanSpace ℝ (Fin D.index)) 1) :
    ((D.descendingCellHomeomorphClosedBall.symm v : D.descendingCellSet) : M) = D.descendingCellOfRescaledCoords v := rfl

theorem mem_sublevelSet_iff_norm_eq_one (x : D.descendingCellSet) :
    (x : M) ∈ sublevelSet f (f p - ε) ↔
      ((D.descendingCellHomeomorphClosedBall x : closedBall (0 : EuclideanSpace ℝ (Fin D.index)) 1) :
        EuclideanSpace ℝ (Fin D.index)) ∈ sphere (0 : EuclideanSpace ℝ (Fin D.index)) 1 := by
  rw [D.mem_sublevelSet_iff_sumSqBelow_eq x.2, descendingCellHomeomorphClosedBall_coe, mem_sphere_zero_iff_norm,
    D.norm_descendingCellRescaledCoords_eq_one_iff]

lemma apply_descendingCellOfRescaledCoords {v : EuclideanSpace ℝ (Fin D.index)} (hv : ‖v‖ ≤ 1) :
    f (D.descendingCellOfRescaledCoords v) = f p - ε * ‖v‖ ^ 2 := by
  rw [D.apply_eq_sub_sumSqBelow_of_mem_descendingCell (D.descendingCellOfRescaledCoords_mem_descendingCell hv), descendingCellOfRescaledCoords,
    D.chart.right_inv (D.descendingCell_subset_chart_target (D.extendByZero_sqrt_smul_mem_descendingCell_of_norm_le_one hv)),
    sumSqBelow_extendByZero D.index_le_finrank, D.sum_sq_sqrt_smul_eq_mul_norm_sq]

def descendingCellInterSublevelHomeomorphSphere :
    ↥(D.descendingCellSet ∩ sublevelSet f (f p - ε)) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin D.index)) 1 :=
  Set.homeomorphOfInverseOn D.descendingCellRescaledCoords D.descendingCellOfRescaledCoords
    (fun x hx => mem_sphere_zero_iff_norm.2 <| (D.norm_descendingCellRescaledCoords_eq_one_iff x).2 <|
      (D.mem_sublevelSet_iff_sumSqBelow_eq hx.1).1 hx.2)
    (fun v hv => by
      have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
      refine ⟨D.descendingCellOfRescaledCoords_mem_descendingCell hv1.le, ?_⟩
      rw [mem_sublevelSet, D.apply_descendingCellOfRescaledCoords hv1.le, hv1]; simp)
    (fun _ hx => D.descendingCellOfRescaledCoords_descendingCellRescaledCoords hx.1)
    (fun _ hv => D.descendingCellRescaledCoords_descendingCellOfRescaledCoords (mem_sphere_zero_iff_norm.1 hv).le)
    (D.continuousOn_descendingCellRescaledCoords.mono (inter_subset_left.trans D.descendingCell_subset_chart_source))
    (D.continuousOn_descendingCellOfRescaledCoords.mono sphere_subset_closedBall)

@[simp] lemma descendingCellInterSublevelHomeomorphSphere_coe (x : ↥(D.descendingCellSet ∩ sublevelSet f (f p - ε))) :
    ((D.descendingCellInterSublevelHomeomorphSphere x : sphere (0 : EuclideanSpace ℝ (Fin D.index)) 1) :
      EuclideanSpace ℝ (Fin D.index)) = D.descendingCellRescaledCoords x := rfl

end CriticalPassageData

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

end
