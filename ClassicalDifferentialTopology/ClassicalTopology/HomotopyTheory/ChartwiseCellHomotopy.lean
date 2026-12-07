import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section

open Set Metric Topology

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radialTruncation (r : ℝ) (w : E) : E := (min 1 (r / ‖w‖)) • w

lemma radialTruncation_of_norm_le {r : ℝ} (_hr : 0 ≤ r) {w : E} (hw : ‖w‖ ≤ r) : radialTruncation r w = w := by
  unfold radialTruncation
  rcases eq_or_lt_of_le (norm_nonneg w) with h | h
  · rw [← h] at hw
    have : w = 0 := norm_eq_zero.mp h.symm
    simp [this]
  · have : 1 ≤ r / ‖w‖ := by rw [le_div_iff₀ h]; simpa using hw
    rw [min_eq_left this, one_smul]

lemma norm_radialTruncation_le {r : ℝ} (hr : 0 ≤ r) (w : E) : ‖radialTruncation r w‖ ≤ r := by
  unfold radialTruncation
  rcases eq_or_lt_of_le (norm_nonneg w) with h | h
  · have : w = 0 := norm_eq_zero.mp h.symm
    simp [this, hr]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc min 1 (r / ‖w‖) * ‖w‖ ≤ (r / ‖w‖) * ‖w‖ := by gcongr; exact min_le_right _ _
      _ = r := div_mul_cancel₀ r h.ne'

lemma continuous_radialTruncation {r : ℝ} (hr : 0 < r) : Continuous (radialTruncation (E := E) r) := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [ContinuousAt, radialTruncation, norm_zero, div_zero]
    simp only [zero_le_one, min_eq_right, zero_smul]
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : E) hε] with v hv
    rw [mem_ball_zero_iff] at hv
    rw [dist_zero_right]
    unfold radialTruncation
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc min 1 (r / ‖v‖) * ‖v‖ ≤ 1 * ‖v‖ := by gcongr; exact min_le_left _ _
      _ < ε := by simpa using hv
  · have hcont : ContinuousAt (fun v : E => (min 1 (r / ‖v‖)) • v) w := by
      apply ContinuousAt.smul _ continuousAt_id
      exact (continuousAt_const.min (continuousAt_const.div continuous_norm.continuousAt
        (norm_ne_zero_iff.mpr hw)))
    exact hcont

end

section

variable {X : Type*} [TopologicalSpace X] {k : ℕ}
  (e : Set X) (χ : e ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)

def cellNorm (y : X) : ℝ :=
  @dite _ (y ∈ e) (Classical.dec _) (fun h => ‖(χ ⟨y, h⟩ : EuclideanSpace ℝ (Fin k))‖) fun _ => 1

variable {e χ}

lemma cellNorm_of_mem {y : X} (h : y ∈ e) : cellNorm e χ y = ‖(χ ⟨y, h⟩ : EuclideanSpace ℝ (Fin k))‖ := by
  simp [cellNorm, h]

lemma cellNorm_of_not_mem {y : X} (h : y ∉ e) : cellNorm e χ y = 1 := by simp [cellNorm, h]

lemma cellNorm_lt_one_of_mem {y : X} (h : y ∈ e) : cellNorm e χ y < 1 := by
  rw [cellNorm_of_mem h]; exact mem_ball_zero_iff.mp (χ ⟨y, h⟩).2

lemma cellNorm_le_one (y : X) : cellNorm e χ y ≤ 1 := by
  by_cases h : y ∈ e
  · exact (cellNorm_lt_one_of_mem h).le
  · rw [cellNorm_of_not_mem h]

lemma mem_of_cellNorm_lt_one {y : X} (h : cellNorm e χ y < 1) : y ∈ e := by
  by_contra hy; rw [cellNorm_of_not_mem hy] at h; exact lt_irrefl _ h

def cellClosedBall (r : ℝ) : Set X := Subtype.val '' (χ.symm '' (Subtype.val ⁻¹' closedBall 0 r))

lemma mem_cellClosedBall_iff {r : ℝ} {y : X} : y ∈ cellClosedBall (χ := χ) r ↔ ∃ h : y ∈ e,
    ‖(χ ⟨y, h⟩ : EuclideanSpace ℝ (Fin k))‖ ≤ r := by
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨b, hb, hby⟩, rfl⟩
    refine ⟨hy, ?_⟩
    have : χ ⟨y, hy⟩ = b := by rw [← hby, Homeomorph.apply_symm_apply]
    rw [this]; simpa using hb
  · rintro ⟨hy, hr⟩
    exact ⟨⟨y, hy⟩, ⟨χ ⟨y, hy⟩, by simpa using hr, χ.symm_apply_apply _⟩, rfl⟩

lemma isCompact_cellClosedBall {r : ℝ} (hr : r < 1) : IsCompact (cellClosedBall (χ := χ) r) := by
  apply IsCompact.image _ continuous_subtype_val
  apply IsCompact.image _ χ.symm.continuous
  refine Topology.IsInducing.subtypeVal.isCompact_preimage'
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) r) ?_
  rw [Subtype.range_val]
  exact closedBall_subset_ball hr

lemma cellNorm_le_iff {r : ℝ} (hr : r < 1) {y : X} : cellNorm e χ y ≤ r ↔ y ∈ cellClosedBall (χ := χ) r := by
  rw [mem_cellClosedBall_iff]
  constructor
  · intro h
    have hy : y ∈ e := mem_of_cellNorm_lt_one (h.trans_lt hr)
    exact ⟨hy, by rwa [cellNorm_of_mem hy] at h⟩
  · rintro ⟨hy, h⟩; rwa [cellNorm_of_mem hy]

variable [T2Space X]

lemma isClosed_cellClosedBall {r : ℝ} (hr : r < 1) : IsClosed (cellClosedBall (χ := χ) r) :=
  (isCompact_cellClosedBall hr).isClosed

variable (e χ) in
theorem continuous_cellNorm (he : IsOpen e) : Continuous (cellNorm e χ) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ e
  · have hcont : Continuous (e.domRestrict (cellNorm e χ)) := by
      have : e.domRestrict (cellNorm e χ) = fun z : e => ‖(χ z : EuclideanSpace ℝ (Fin k))‖ := by
        funext z; exact cellNorm_of_mem z.2
      rw [this]
      exact continuous_norm.comp (continuous_subtype_val.comp χ.continuous)
    have hw : ContinuousWithinAt (cellNorm e χ) e y := by
      rw [continuousWithinAt_iff_continuousAt_restrict _ hy]
      exact hcont.continuousAt
    exact hw.continuousAt (he.mem_nhds hy)
  · rw [ContinuousAt, cellNorm_of_not_mem hy, Metric.tendsto_nhds]
    intro ε hε
    have hr : 1 - ε / 2 < 1 := by linarith
    have hmem : (cellClosedBall (χ := χ) (1 - ε / 2))ᶜ ∈ 𝓝 y := by
      apply (isClosed_cellClosedBall hr).isOpen_compl.mem_nhds
      intro h
      exact hy (mem_of_cellNorm_lt_one (((cellNorm_le_iff hr).mpr h).trans_lt hr))
    filter_upwards [hmem] with z hz
    have h1 : 1 - ε / 2 < cellNorm e χ z := by
      by_contra h; exact hz ((cellNorm_le_iff hr).mp (not_lt.mp h))
    have h2 := cellNorm_le_one (e := e) (χ := χ) z
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end

section

variable {D : Type*} [TopologicalSpace D] {n : ℕ} (ι : C(D, Fin n → ℝ))

def contDiffOnePullbackSubalgebra : Subalgebra ℝ C(D, ℝ) where
  carrier := {g | ∃ h : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 h ∧ ∀ x, g x = h (ι x)}
  mul_mem' := by
    rintro a b ⟨ha, hca, hae⟩ ⟨hb, hcb, hbe⟩
    exact ⟨ha * hb, ContDiff.mul hca hcb, fun x => by simp [hae x, hbe x]⟩
  add_mem' := by
    rintro a b ⟨ha, hca, hae⟩ ⟨hb, hcb, hbe⟩
    exact ⟨ha + hb, ContDiff.add hca hcb, fun x => by simp [hae x, hbe x]⟩
  algebraMap_mem' r := ⟨fun _ => r, contDiff_const, fun x => by simp⟩

lemma contDiffOnePullbackSubalgebra_separatesPoints (hι : Function.Injective ι) : (contDiffOnePullbackSubalgebra ι).SeparatesPoints := by
  intro x y hxy
  have : ι x ≠ ι y := fun h => hxy (hι h)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp this
  refine ⟨_, ⟨⟨fun z => ι z j, (continuous_apply j).comp ι.continuous⟩,
    ⟨fun v => v j, contDiff_apply ℝ ℝ j, fun _ => rfl⟩, rfl⟩, hj⟩

theorem exists_contDiff_one_abs_sub_lt (hι : Function.Injective ι) (F : C(D, ℝ)) {K : Set D} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 h ∧ ∀ x ∈ K, |h (ι x) - F x| < ε := by
  obtain ⟨g, ⟨h, hh, hg⟩, hgK⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    (contDiffOnePullbackSubalgebra_separatesPoints ι hι) F hK hε
  exact ⟨h, hh, fun x hx => by simpa [hg x] using hgK x hx⟩

lemma norm_lt_of_forall_abs_apply_le {k : ℕ} (v : EuclideanSpace ℝ (Fin k)) {δ ε : ℝ} (_hδ : 0 ≤ δ) (hε : 0 < ε)
    (hv : ∀ j, |v j| ≤ δ) (hk : (k : ℝ) * δ ^ 2 < ε ^ 2) : ‖v‖ < ε := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' hε]
  calc ∑ j, ‖v j‖ ^ 2 ≤ ∑ _j : Fin k, δ ^ 2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (by simpa using hv j) 2
    _ = k * δ ^ 2 := by simp
    _ < ε ^ 2 := hk

theorem exists_contDiff_one_norm_sub_lt (hι : Function.Injective ι) {k : ℕ}
    (F : C(D, EuclideanSpace ℝ (Fin k))) {K : Set D} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : (Fin n → ℝ) → EuclideanSpace ℝ (Fin k), ContDiff ℝ 1 h ∧ ∀ x ∈ K, ‖h (ι x) - F x‖ < ε := by
  have hε' : 0 < ε / (k + 1) := by positivity
  have hF : ∀ j : Fin k, ∃ h : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 h ∧ ∀ x ∈ K, |h (ι x) - F x j| < ε / (k + 1) :=
    fun j => exists_contDiff_one_abs_sub_lt ι hι ⟨fun x => F x j,
      (EuclideanSpace.proj j).continuous.comp F.continuous⟩ hK hε'
  choose h hh hK' using hF
  refine ⟨fun v => (EuclideanSpace.equiv (Fin k) ℝ).symm (fun j => h j v), ?_, ?_⟩
  · exact ((EuclideanSpace.equiv (Fin k) ℝ).symm.contDiff (n := 1)).comp (contDiff_pi.mpr hh)
  · intro x hx
    apply norm_lt_of_forall_abs_apply_le _ hε'.le hε (δ := ε / (k + 1))
    · intro j
      exact (hK' j x hx).le
    · have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hpos : 0 < (ε / (k + 1)) ^ 2 := by positivity
      have hk2 : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
      calc (k : ℝ) * (ε / (k + 1)) ^ 2 < ((k : ℝ) + 1) * (ε / (k + 1)) ^ 2 := by nlinarith
        _ ≤ ((k : ℝ) + 1) ^ 2 * (ε / (k + 1)) ^ 2 := by nlinarith
        _ = ε ^ 2 := by field_simp

end

section

variable {D : Type*} [TopologicalSpace D] {n : ℕ}
  {X : Type*} [TopologicalSpace X] {k : ℕ}

lemma norm_one_sub_smul_add_smul_lt_one (a : Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) (b : EuclideanSpace ℝ (Fin k))
    (hb : ‖b‖ ≤ 7 / 8) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖(1 - s) • (a : EuclideanSpace ℝ (Fin k)) + s • b‖ < 1 := by
  have ha : ‖(a : EuclideanSpace ℝ (Fin k))‖ < 1 := mem_ball_zero_iff.mp a.2
  calc ‖(1 - s) • (a : EuclideanSpace ℝ (Fin k)) + s • b‖
        ≤ ‖(1 - s) • (a : EuclideanSpace ℝ (Fin k))‖ + ‖s • b‖ := norm_add_le _ _
    _ = (1 - s) * ‖(a : EuclideanSpace ℝ (Fin k))‖ + s * ‖b‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
          abs_of_nonneg hs0]
    _ < 1 := by
        have h1 : (1 - s) * ‖(a : EuclideanSpace ℝ (Fin k))‖ ≤ 1 - s := by nlinarith
        have h2 : s * ‖b‖ ≤ s * (7 / 8) := by nlinarith
        rcases eq_or_lt_of_le hs0 with h0 | h0
        · rw [← h0]; simpa using ha
        · linarith

def piecewiseLinearCutoff (s : ℝ) : ℝ := max 0 (min 1 (2 - 4 * s))

lemma continuous_piecewiseLinearCutoff : Continuous piecewiseLinearCutoff :=
  continuous_const.max (continuous_const.min (continuous_const.sub (continuous_const.mul continuous_id)))

lemma piecewiseLinearCutoff_nonneg (s : ℝ) : 0 ≤ piecewiseLinearCutoff s := le_max_left _ _
lemma piecewiseLinearCutoff_le_one (s : ℝ) : piecewiseLinearCutoff s ≤ 1 := max_le zero_le_one (min_le_left _ _)
lemma piecewiseLinearCutoff_eq_one {s : ℝ} (h : s ≤ 1 / 4) : piecewiseLinearCutoff s = 1 := by
  unfold piecewiseLinearCutoff; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
lemma piecewiseLinearCutoff_eq_zero {s : ℝ} (h : 1 / 2 ≤ s) : piecewiseLinearCutoff s = 0 := by
  unfold piecewiseLinearCutoff; rw [max_eq_left]; exact min_le_of_right_le (by linarith)
lemma lt_half_of_piecewiseLinearCutoff_pos {s : ℝ} (h : 0 < piecewiseLinearCutoff s) : s < 1 / 2 := by
  by_contra h'; rw [piecewiseLinearCutoff_eq_zero (not_lt.mp h')] at h; exact lt_irrefl _ h
lemma quarter_lt_of_piecewiseLinearCutoff_lt_one {s : ℝ} (h : piecewiseLinearCutoff s < 1) : 1 / 4 < s := by
  by_contra h'; rw [piecewiseLinearCutoff_eq_one (not_lt.mp h')] at h; exact lt_irrefl _ h

structure CellChartHomotopyData (D X : Type*) [TopologicalSpace D] [TopologicalSpace X] (k : ℕ) where
  map : C(D, X)
  cell : Set X
  chart : cell ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1
  weight : C(D, ℝ)
  weight_nonneg : ∀ x, 0 ≤ weight x
  weight_le_one : ∀ x, weight x ≤ 1
  approximant : C(D, EuclideanSpace ℝ (Fin k))
  norm_approximant_le : ∀ x, ‖approximant x‖ ≤ 7 / 8

namespace CellChartHomotopyData

variable (M : CellChartHomotopyData D X k)

def cellCoord (x : {x : D // M.map x ∈ M.cell}) : EuclideanSpace ℝ (Fin k) :=
  (M.chart ⟨M.map x.1, x.2⟩ : EuclideanSpace ℝ (Fin k))

lemma continuous_cellCoord : Continuous M.cellCoord :=
  continuous_subtype_val.comp (M.chart.continuous.comp (by
    have := M.map.continuous; fun_prop))

def interpolatedPoint (p : unitInterval × {x : D // M.map x ∈ M.cell}) : Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1 :=
  ⟨(1 - ((p.1 : ℝ) * M.weight p.2.1)) • M.cellCoord p.2 + ((p.1 : ℝ) * M.weight p.2.1) • M.approximant p.2.1,
    mem_ball_zero_iff.mpr (norm_one_sub_smul_add_smul_lt_one _ _ (M.norm_approximant_le _)
      (mul_nonneg p.1.2.1 (M.weight_nonneg _)) (mul_le_one₀ p.1.2.2 (M.weight_nonneg _) (M.weight_le_one _)))⟩

lemma coe_interpolatedPoint (p : unitInterval × {x : D // M.map x ∈ M.cell}) :
    (M.interpolatedPoint p : EuclideanSpace ℝ (Fin k)) =
      (1 - ((p.1 : ℝ) * M.weight p.2.1)) • M.cellCoord p.2 + ((p.1 : ℝ) * M.weight p.2.1) • M.approximant p.2.1 :=
  rfl

lemma continuous_interpolatedPoint : Continuous M.interpolatedPoint := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun p : unitInterval × {x : D // M.map x ∈ M.cell} => (p.1 : ℝ) * M.weight p.2.1 :=
    (continuous_subtype_val.comp continuous_fst).mul
      (M.weight.continuous.comp (continuous_subtype_val.comp continuous_snd))
  have h2 : Continuous fun p : unitInterval × {x : D // M.map x ∈ M.cell} => M.cellCoord p.2 :=
    M.continuous_cellCoord.comp continuous_snd
  have h3 : Continuous fun p : unitInterval × {x : D // M.map x ∈ M.cell} => M.approximant p.2.1 :=
    M.approximant.continuous.comp (continuous_subtype_val.comp continuous_snd)
  exact ((continuous_const.sub h1).smul h2).add (h1.smul h3)

def homotopyOnPreimage (p : unitInterval × {x : D // M.map x ∈ M.cell}) : X := (M.chart.symm (M.interpolatedPoint p) : X)

lemma continuous_homotopyOnPreimage : Continuous M.homotopyOnPreimage :=
  continuous_subtype_val.comp (M.chart.symm.continuous.comp M.continuous_interpolatedPoint)

lemma homotopyOnPreimage_mem_cell (p : unitInterval × {x : D // M.map x ∈ M.cell}) : M.homotopyOnPreimage p ∈ M.cell := (M.chart.symm _).2

lemma homotopyOnPreimage_eq_of_mul_weight_eq_zero (t : unitInterval) (x : {x : D // M.map x ∈ M.cell})
    (h0 : (t : ℝ) * M.weight x.1 = 0) : M.homotopyOnPreimage (t, x) = M.map x.1 := by
  have : M.interpolatedPoint (t, x) = M.chart ⟨M.map x.1, x.2⟩ := by
    apply Subtype.ext
    rw [coe_interpolatedPoint]
    change (1 - ((t : ℝ) * M.weight x.1)) • M.cellCoord x + ((t : ℝ) * M.weight x.1) • M.approximant x.1 = M.cellCoord x
    rw [h0]; simp
  unfold homotopyOnPreimage
  rw [this, Homeomorph.symm_apply_apply]

def gluedHomotopy (p : unitInterval × D) : X :=
  @dite _ (M.map p.2 ∈ M.cell) (Classical.dec _) (fun hx => M.homotopyOnPreimage (p.1, ⟨p.2, hx⟩)) fun _ => M.map p.2

lemma gluedHomotopy_of_mem (t : unitInterval) (x : D) (hx : M.map x ∈ M.cell) :
    M.gluedHomotopy (t, x) = M.homotopyOnPreimage (t, ⟨x, hx⟩) := dif_pos hx

lemma gluedHomotopy_of_not_mem (t : unitInterval) (x : D) (hx : M.map x ∉ M.cell) : M.gluedHomotopy (t, x) = M.map x :=
  dif_neg hx

lemma gluedHomotopy_eq_of_weight_eq_zero (t : unitInterval) (x : D) (h0 : M.weight x = 0) : M.gluedHomotopy (t, x) = M.map x := by
  by_cases hx : M.map x ∈ M.cell
  · rw [gluedHomotopy_of_mem M t x hx]; exact M.homotopyOnPreimage_eq_of_mul_weight_eq_zero t ⟨x, hx⟩ (by rw [h0, mul_zero])
  · exact gluedHomotopy_of_not_mem M t x hx

lemma gluedHomotopy_zero (x : D) : M.gluedHomotopy (0, x) = M.map x := by
  by_cases hx : M.map x ∈ M.cell
  · rw [gluedHomotopy_of_mem M 0 x hx]; exact M.homotopyOnPreimage_eq_of_mul_weight_eq_zero 0 ⟨x, hx⟩ (by simp)
  · exact gluedHomotopy_of_not_mem M 0 x hx

lemma gluedHomotopy_mem_cell (t : unitInterval) (x : D) (hx : M.map x ∈ M.cell) : M.gluedHomotopy (t, x) ∈ M.cell := by
  rw [gluedHomotopy_of_mem M t x hx]; exact M.homotopyOnPreimage_mem_cell _

lemma continuous_gluedHomotopy (he : IsOpen M.cell)
    (hφ : ∀ x, M.map x ∉ M.cell → ∀ᶠ y in 𝓝 x, M.weight y = 0) : Continuous M.gluedHomotopy := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  by_cases hx : M.map x ∈ M.cell
  · have hO : IsOpen {p : unitInterval × D | M.map p.2 ∈ M.cell} :=
      (he.preimage M.map.continuous).preimage continuous_snd
    have hOn : ContinuousOn M.gluedHomotopy {p : unitInterval × D | M.map p.2 ∈ M.cell} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : Set.domRestrict {p : unitInterval × D | M.map p.2 ∈ M.cell} M.gluedHomotopy =
          fun p => M.homotopyOnPreimage (p.1.1, ⟨p.1.2, p.2⟩) := by
        funext p; exact gluedHomotopy_of_mem M _ _ p.2
      rw [this]
      exact M.continuous_homotopyOnPreimage.comp (by fun_prop)
    exact hOn.continuousAt (hO.mem_nhds hx)
  · have hev : ∀ᶠ p in 𝓝 (t, x), M.gluedHomotopy p = M.map p.2 := by
      have := (hφ x hx)
      have h2 : ∀ᶠ p : unitInterval × D in 𝓝 (t, x), M.weight p.2 = 0 :=
        (continuous_snd.tendsto (t, x)).eventually this
      filter_upwards [h2] with p hp
      exact gluedHomotopy_eq_of_weight_eq_zero M p.1 p.2 hp
    exact (M.map.continuous.comp continuous_snd).continuousAt.congr
      (Filter.EventuallyEq.symm hev)

def homotopyRel (he : IsOpen M.cell) (hφ : ∀ x, M.map x ∉ M.cell → ∀ᶠ y in 𝓝 x, M.weight y = 0) :
    M.map.HomotopyRel ⟨fun x => M.gluedHomotopy (1, x), (M.continuous_gluedHomotopy he hφ).comp (by fun_prop)⟩
      {x | M.map x ∉ M.cell} where
  toFun := M.gluedHomotopy
  continuous_toFun := M.continuous_gluedHomotopy he hφ
  map_zero_left := M.gluedHomotopy_zero
  map_one_left _ := rfl
  prop' t x hx := M.gluedHomotopy_of_not_mem t x hx

end CellChartHomotopyData

theorem exists_homotopyRel_forall_apply_ne_chartSymm [CompactSpace D] [T2Space X] (ι : C(D, Fin n → ℝ))
    (hι : Function.Injective ι) {e : Set X} (he : IsOpen e)
    (χ : e ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) (hnk : n < k) (f : C(D, X)) :
    ∃ (f₁ : C(D, X)) (H : f.HomotopyRel f₁ {x | f x ∉ e}),
      (∀ t x, f x ∈ e → H (t, x) ∈ e) ∧
        ∃ p : Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1, ‖(p : EuclideanSpace ℝ (Fin k))‖ < 1 / 8 ∧
          ∀ x, f₁ x ≠ (χ.symm p : X) := by
  have hNc : Continuous (cellNorm e χ) := continuous_cellNorm e χ he
  let φ : C(D, ℝ) := ⟨fun x => piecewiseLinearCutoff (cellNorm e χ (f x)), continuous_piecewiseLinearCutoff.comp (hNc.comp f.continuous)⟩
  have hφ_def : ∀ x, φ x = piecewiseLinearCutoff (cellNorm e χ (f x)) := fun _ => rfl
  have hKc : IsCompact {x : D | cellNorm e χ (f x) ≤ 3 / 4} :=
    (isClosed_le (hNc.comp f.continuous) continuous_const).isCompact
  have h34 : (3 : ℝ) / 4 < 1 := by norm_num
  have hKe : {x : D | cellNorm e χ (f x) ≤ 3 / 4} ⊆ {x | f x ∈ e} := by
    intro x hx
    rw [Set.mem_setOf_eq] at hx ⊢
    exact mem_of_cellNorm_lt_one (hx.trans_lt h34)
  have hK'c : IsCompact (Subtype.val ⁻¹' {x : D | cellNorm e χ (f x) ≤ 3 / 4} : Set {x : D // f x ∈ e}) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hKc (by erw [Subtype.range_val]; exact hKe)
  let F : C({x : D // f x ∈ e}, EuclideanSpace ℝ (Fin k)) :=
    ⟨fun x => (χ ⟨f x.1, x.2⟩ : EuclideanSpace ℝ (Fin k)),
    continuous_subtype_val.comp (χ.continuous.comp (by have := f.continuous; fun_prop))⟩
  let ι' : C({x : D // f x ∈ e}, Fin n → ℝ) := ι.comp ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨h, hh, hhK⟩ := exists_contDiff_one_norm_sub_lt ι' (hι.comp Subtype.val_injective) F hK'c
    (by norm_num : (0 : ℝ) < 1 / 8)
  let g : C(D, EuclideanSpace ℝ (Fin k)) := ⟨fun x => radialTruncation (7 / 8) (h (ι x)),
    (continuous_radialTruncation (by norm_num)).comp (hh.continuous.comp ι.continuous)⟩
  have hg_eq : ∀ x : D, cellNorm e χ (f x) ≤ 3 / 4 → ∀ hx : f x ∈ e,
      g x = h (ι x) ∧ ‖g x - (χ ⟨f x, hx⟩ : EuclideanSpace ℝ (Fin k))‖ < 1 / 8 := by
    intro x hxK hx
    have happ : ‖h (ι x) - (χ ⟨f x, hx⟩ : EuclideanSpace ℝ (Fin k))‖ < 1 / 8 := hhK ⟨x, hx⟩ hxK
    have hfx : ‖(χ ⟨f x, hx⟩ : EuclideanSpace ℝ (Fin k))‖ ≤ 3 / 4 := by
      rw [← cellNorm_of_mem hx]; exact hxK
    have hnorm : ‖h (ι x)‖ ≤ 7 / 8 := by
      have := norm_le_norm_add_norm_sub' (h (ι x)) (χ ⟨f x, hx⟩ : EuclideanSpace ℝ (Fin k))
      linarith
    have hg : g x = h (ι x) := radialTruncation_of_norm_le (by norm_num) hnorm
    exact ⟨hg, by rw [hg]; exact happ⟩
  let M : CellChartHomotopyData D X k :=
    { map := f, cell := e, chart := χ, weight := φ, weight_nonneg := fun x => piecewiseLinearCutoff_nonneg _,
      weight_le_one := fun x => piecewiseLinearCutoff_le_one _, approximant := g, norm_approximant_le := fun x => norm_radialTruncation_le (by norm_num) _ }
  have hφloc : ∀ x, f x ∉ e → ∀ᶠ y in 𝓝 x, φ y = 0 := by
    intro x hx
    have h1 : cellNorm e χ (f x) = 1 := cellNorm_of_not_mem hx
    have hO : IsOpen {y : D | 1 / 2 < cellNorm e χ (f y)} := isOpen_lt continuous_const (hNc.comp f.continuous)
    filter_upwards [hO.mem_nhds (show 1 / 2 < cellNorm e χ (f x) by rw [h1]; norm_num)] with y hy
    exact piecewiseLinearCutoff_eq_zero hy.le
  refine ⟨_, M.homotopyRel he hφloc, fun t x hx => M.gluedHomotopy_mem_cell t x hx, ?_⟩
  have hdense : Dense (Set.range h)ᶜ := by
    apply hh.dense_compl_range_of_finrank_lt_finrank
    simpa using hnk
  obtain ⟨p', hp'ball, hp'⟩ : ∃ p' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) (1 / 8), p' ∉ Set.range h := by
    obtain ⟨p', hp'⟩ := hdense.exists_mem_open Metric.isOpen_ball
      ⟨(0 : EuclideanSpace ℝ (Fin k)), Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 8)⟩
    exact ⟨p', hp'.2, hp'.1⟩
  have hp'1 : p' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1 :=
    Metric.ball_subset_ball (by norm_num) hp'ball
  have hp'n : ‖p'‖ < 1 / 8 := mem_ball_zero_iff.mp hp'ball
  refine ⟨⟨p', hp'1⟩, hp'n, fun x hxp => ?_⟩
  change M.gluedHomotopy (1, x) = _ at hxp
  by_cases hx : f x ∈ e
  · rw [M.gluedHomotopy_of_mem 1 x hx] at hxp
    have hq : (M.interpolatedPoint (1, ⟨x, hx⟩) : EuclideanSpace ℝ (Fin k)) = p' := by
      have h2 := χ.symm.injective (Subtype.ext hxp)
      exact congrArg Subtype.val h2
    rw [CellChartHomotopyData.coe_interpolatedPoint] at hq
    change (1 - ((1 : ℝ) * φ x)) • (χ ⟨f x, hx⟩ : EuclideanSpace ℝ (Fin k)) + ((1 : ℝ) * φ x) • g x = p' at hq
    rw [one_mul] at hq
    by_cases hφx : φ x = 1
    · rw [hφx, sub_self, zero_smul, zero_add, one_smul] at hq
      have hxK : cellNorm e χ (f x) ≤ 3 / 4 := by
        by_contra hc
        have : φ x = 0 := piecewiseLinearCutoff_eq_zero (by linarith [not_le.mp hc])
        rw [this] at hφx; exact zero_ne_one hφx
      rw [(hg_eq x hxK hx).1] at hq
      exact hp' ⟨ι x, hq⟩
    · have hlt : φ x < 1 := lt_of_le_of_ne (piecewiseLinearCutoff_le_one _) hφx
      have hquarter : 1 / 4 < ‖(χ ⟨f x, hx⟩ : EuclideanSpace ℝ (Fin k))‖ := by
        rw [← cellNorm_of_mem hx]; exact quarter_lt_of_piecewiseLinearCutoff_lt_one hlt
      have hdiff : ‖p' - (χ ⟨f x, hx⟩ : EuclideanSpace ℝ (Fin k))‖ < 1 / 8 := by
        rw [← hq]
        have : (1 - φ x) • (χ ⟨f x, hx⟩ : EuclideanSpace ℝ (Fin k)) + φ x • g x
            - (χ ⟨f x, hx⟩ : EuclideanSpace ℝ (Fin k)) =
            φ x • (g x - (χ ⟨f x, hx⟩ : EuclideanSpace ℝ (Fin k))) := by
          rw [smul_sub, sub_smul, one_smul]; abel
        have hφ0 : 0 ≤ φ x := piecewiseLinearCutoff_nonneg _
        have hφ1 : φ x ≤ 1 := piecewiseLinearCutoff_le_one _
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hφ0]
        by_cases h0 : φ x = 0
        · rw [h0, zero_mul]; norm_num
        · have hpos : 0 < φ x := lt_of_le_of_ne (piecewiseLinearCutoff_nonneg _) (Ne.symm h0)
          have hxK : cellNorm e χ (f x) ≤ 3 / 4 := by
            have := lt_half_of_piecewiseLinearCutoff_pos (s := cellNorm e χ (f x)) hpos; linarith
          calc φ x * ‖g x - (χ ⟨f x, hx⟩ : EuclideanSpace ℝ (Fin k))‖
                ≤ 1 * ‖g x - (χ ⟨f x, hx⟩ : EuclideanSpace ℝ (Fin k))‖ := by
                gcongr
            _ < 1 / 8 := by rw [one_mul]; exact (hg_eq x hxK hx).2
      have htri : ‖(χ ⟨f x, hx⟩ : EuclideanSpace ℝ (Fin k))‖ ≤
          ‖(χ ⟨f x, hx⟩ : EuclideanSpace ℝ (Fin k)) - p'‖ + ‖p'‖ := by
        have := norm_add_le ((χ ⟨f x, hx⟩ : EuclideanSpace ℝ (Fin k)) - p') p'
        rwa [sub_add_cancel] at this
      rw [norm_sub_rev] at htri
      linarith
  · rw [M.gluedHomotopy_of_not_mem 1 x hx] at hxp
    exact hx (hxp ▸ (χ.symm _).2)

theorem exists_homotopyRel_forall_apply_ne [CompactSpace D] [T2Space X] (ι : C(D, Fin n → ℝ))
    (hι : Function.Injective ι) {e : Set X} (he : IsOpen e)
    (χ : e ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) (hnk : n < k) (f : C(D, X)) :
    ∃ (f₁ : C(D, X)) (H : f.HomotopyRel f₁ {x | f x ∉ e}),
      (∀ t x, f x ∈ e → H (t, x) ∈ e) ∧ ∃ p ∈ e, ∀ x, f₁ x ≠ p := by
  obtain ⟨f₁, H, hH, p, -, hp⟩ := exists_homotopyRel_forall_apply_ne_chartSymm ι hι he χ hnk f
  exact ⟨f₁, H, hH, χ.symm p, (χ.symm p).2, hp⟩

end

section

variable {X : Type*} [TopologicalSpace X] [T2Space X] {k : ℕ}
  {e : Set X} (he : IsOpen e) (χ : e ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)

lemma abs_piecewiseLinearCutoff_sub_le (s s' : ℝ) : |piecewiseLinearCutoff s - piecewiseLinearCutoff s'| ≤ 4 * |s - s'| := by
  unfold piecewiseLinearCutoff
  calc |max 0 (min 1 (2 - 4 * s)) - max 0 (min 1 (2 - 4 * s'))|
      ≤ |min 1 (2 - 4 * s) - min 1 (2 - 4 * s')| := by
        rw [max_comm 0, max_comm 0]; exact abs_max_sub_max_le_abs _ _ _
    _ ≤ |(2 - 4 * s) - (2 - 4 * s')| := by
        refine (abs_min_sub_min_le_max 1 (2 - 4 * s) 1 (2 - 4 * s')).trans ?_
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    _ = 4 * |s - s'| := by
        rw [show (2 - 4 * s) - (2 - 4 * s') = -(4 * (s - s')) by ring, abs_neg, abs_mul,
          abs_of_pos (by norm_num : (0:ℝ) < 4)]

def centringWeight (y : X) : ℝ := piecewiseLinearCutoff (2 * cellNorm e χ y)

include he in
lemma continuous_of_continuousOn_of_eq_zero_of_half_le_cellNorm (ψ : X → EuclideanSpace ℝ (Fin k)) (hψe : ContinuousOn ψ e)
    (hψ0 : ∀ y, 1 / 2 ≤ cellNorm e χ y → ψ y = 0) : Continuous ψ := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ e
  · exact hψe.continuousAt (he.mem_nhds hy)
  · have hN : Continuous (cellNorm e χ) := continuous_cellNorm e χ he
    have hO : IsOpen {z : X | 1 / 2 < cellNorm e χ z} := isOpen_lt continuous_const hN
    have hmem : {z : X | 1 / 2 < cellNorm e χ z} ∈ 𝓝 y :=
      hO.mem_nhds (by change 1/2 < cellNorm e χ y; rw [cellNorm_of_not_mem hy]; norm_num)
    have hev : ψ =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hmem] with z hz; exact hψ0 z hz.le
    exact (continuousAt_const.congr hev.symm)

def truncatedCellCoord (y : X) : EuclideanSpace ℝ (Fin k) :=
  @dite _ (y ∈ e) (Classical.dec _)
    (fun h => piecewiseLinearCutoff (cellNorm e χ y) • (χ ⟨y, h⟩ : EuclideanSpace ℝ (Fin k))) fun _ => 0

lemma truncatedCellCoord_of_cellNorm_le {y : X} (hy : y ∈ e) (h : cellNorm e χ y ≤ 1 / 4) :
    truncatedCellCoord χ y = (χ ⟨y, hy⟩ : EuclideanSpace ℝ (Fin k)) := by
  unfold truncatedCellCoord; rw [dif_pos hy, piecewiseLinearCutoff_eq_one h, one_smul]

include he in
lemma continuous_truncatedCellCoord : Continuous (truncatedCellCoord (e := e) χ) := by
  apply continuous_of_continuousOn_of_eq_zero_of_half_le_cellNorm he χ
  · rw [continuousOn_iff_continuous_domRestrict]
    have : e.domRestrict (truncatedCellCoord (e := e) χ) =
        fun z : e => piecewiseLinearCutoff (cellNorm e χ z) • (χ z : EuclideanSpace ℝ (Fin k)) := by
      funext z; unfold truncatedCellCoord; rw [Set.domRestrict_apply, dif_pos z.2]
    rw [this]
    exact ((continuous_piecewiseLinearCutoff.comp ((continuous_cellNorm e χ he).comp continuous_subtype_val)).smul
      (continuous_subtype_val.comp χ.continuous))
  · intro y hy
    unfold truncatedCellCoord
    by_cases h : y ∈ e
    · rw [dif_pos h, piecewiseLinearCutoff_eq_zero hy, zero_smul]
    · rw [dif_neg h]

def centringData (p : EuclideanSpace ℝ (Fin k)) (hp : ‖p‖ < 1 / 8) : CellChartHomotopyData X X k where
  map := ContinuousMap.id X
  cell := e
  chart := χ
  weight := ⟨centringWeight (e := e) χ, continuous_piecewiseLinearCutoff.comp (continuous_const.mul (continuous_cellNorm e χ he))⟩
  weight_nonneg _ := piecewiseLinearCutoff_nonneg _
  weight_le_one _ := piecewiseLinearCutoff_le_one _
  approximant := ⟨fun y => radialTruncation (7 / 8) (truncatedCellCoord (e := e) χ y - p),
    (continuous_radialTruncation (by norm_num)).comp ((continuous_truncatedCellCoord he χ).sub continuous_const)⟩
  norm_approximant_le _ := norm_radialTruncation_le (by norm_num) _

variable {he χ}

lemma centringData_approximant_eq (p : EuclideanSpace ℝ (Fin k)) (hp : ‖p‖ < 1 / 8) {y : X} (hy : y ∈ e)
    (h : cellNorm e χ y ≤ 1 / 4) :
    (centringData he χ p hp).approximant y = (χ ⟨y, hy⟩ : EuclideanSpace ℝ (Fin k)) - p := by
  change radialTruncation (7 / 8) (truncatedCellCoord χ y - p) = _
  rw [truncatedCellCoord_of_cellNorm_le χ hy h]
  apply radialTruncation_of_norm_le (by norm_num)
  have : ‖(χ ⟨y, hy⟩ : EuclideanSpace ℝ (Fin k))‖ ≤ 1 / 4 := by
    rw [← cellNorm_of_mem hy]; exact h
  calc ‖(χ ⟨y, hy⟩ : EuclideanSpace ℝ (Fin k)) - p‖
        ≤ ‖(χ ⟨y, hy⟩ : EuclideanSpace ℝ (Fin k))‖ + ‖p‖ := norm_sub_le _ _
    _ ≤ 7 / 8 := by linarith

lemma centringData_interpolatedPoint_one (p : EuclideanSpace ℝ (Fin k)) (hp : ‖p‖ < 1 / 8) (y : {y : X // y ∈ e}) :
    ((centringData he χ p hp).interpolatedPoint (1, y) : EuclideanSpace ℝ (Fin k)) =
      (χ ⟨y.1, y.2⟩ : EuclideanSpace ℝ (Fin k)) -
        piecewiseLinearCutoff (2 * ‖(χ ⟨y.1, y.2⟩ : EuclideanSpace ℝ (Fin k))‖) • p := by
  rw [CellChartHomotopyData.coe_interpolatedPoint]
  change (1 - ((1 : ℝ) * centringWeight χ y.1)) • (χ ⟨y.1, y.2⟩ : EuclideanSpace ℝ (Fin k)) +
    ((1 : ℝ) * centringWeight χ y.1) • (centringData he χ p hp).approximant y.1 = _
  rw [one_mul, centringWeight, cellNorm_of_mem y.2]
  by_cases h : cellNorm e χ y.1 ≤ 1 / 4
  · rw [centringData_approximant_eq p hp y.2 h, smul_sub, sub_smul, one_smul]; abel
  · have h0 : piecewiseLinearCutoff (2 * ‖(χ ⟨y.1, y.2⟩ : EuclideanSpace ℝ (Fin k))‖) = 0 := by
      apply piecewiseLinearCutoff_eq_zero; rw [← cellNorm_of_mem y.2]; linarith [not_le.mp h]
    rw [h0]; simp

lemma sub_piecewiseLinearCutoff_smul_injective (p : EuclideanSpace ℝ (Fin k)) (hp : ‖p‖ < 1 / 8) :
    Function.Injective fun w : EuclideanSpace ℝ (Fin k) => w - piecewiseLinearCutoff (2 * ‖w‖) • p := by
  intro w w' h
  simp only at h
  have hdiff : w - w' = (piecewiseLinearCutoff (2 * ‖w‖) - piecewiseLinearCutoff (2 * ‖w'‖)) • p := by
    rw [sub_smul]; rw [sub_eq_sub_iff_sub_eq_sub] at h; exact h
  have hle : ‖w - w'‖ ≤ 8 * ‖p‖ * ‖w - w'‖ := by
    have h1 := abs_piecewiseLinearCutoff_sub_le (2 * ‖w‖) (2 * ‖w'‖)
    have h2 : |2 * ‖w‖ - 2 * ‖w'‖| ≤ 2 * ‖w - w'‖ := by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by norm_num)
    have h3 : ‖w - w'‖ = |piecewiseLinearCutoff (2 * ‖w‖) - piecewiseLinearCutoff (2 * ‖w'‖)| * ‖p‖ := by
      conv_lhs => rw [hdiff]
      rw [norm_smul, Real.norm_eq_abs]
    calc ‖w - w'‖ = |piecewiseLinearCutoff (2 * ‖w‖) - piecewiseLinearCutoff (2 * ‖w'‖)| * ‖p‖ := h3
      _ ≤ (4 * |2 * ‖w‖ - 2 * ‖w'‖|) * ‖p‖ := by gcongr
      _ ≤ (4 * (2 * ‖w - w'‖)) * ‖p‖ := by gcongr
      _ = 8 * ‖p‖ * ‖w - w'‖ := by ring
  have hlt : 8 * ‖p‖ < 1 := by linarith
  by_contra hne
  have hpos : 0 < ‖w - w'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  nlinarith

theorem exists_homotopyRel_forall_apply_ne_chartCentre {D : Type*} [TopologicalSpace D] [CompactSpace D] {n : ℕ}
    (ι : C(D, Fin n → ℝ)) (hι : Function.Injective ι) (he : IsOpen e)
    (χ : e ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) (hnk : n < k) (f : C(D, X)) :
    ∃ (f₂ : C(D, X)) (H : f.HomotopyRel f₂ {x | f x ∉ e}),
      (∀ t x, f x ∈ e → H (t, x) ∈ e) ∧
        ∀ x, f₂ x ≠ (χ.symm ⟨0, Metric.mem_ball_self one_pos⟩ : X) := by
  obtain ⟨f₁, H, hH, p, hp, hmiss⟩ := exists_homotopyRel_forall_apply_ne_chartSymm ι hι he χ hnk f
  let M := centringData he χ (p : EuclideanSpace ℝ (Fin k)) hp
  have hφloc : ∀ y, M.map y ∉ M.cell → ∀ᶠ z in 𝓝 y, M.weight z = 0 := by
    intro y hy
    have hN : Continuous (cellNorm e χ) := continuous_cellNorm e χ he
    have hO : IsOpen {z : X | 1 / 2 < cellNorm e χ z} := isOpen_lt continuous_const hN
    have h1 : cellNorm e χ y = 1 := cellNorm_of_not_mem hy
    filter_upwards [hO.mem_nhds (show 1/2 < cellNorm e χ y by rw [h1]; norm_num)] with z hz
    exact piecewiseLinearCutoff_eq_zero (by change 1/2 ≤ 2 * cellNorm e χ z; linarith)
  let T := M.homotopyRel he hφloc
  have hf₁e : ∀ x, f x ∈ e → f₁ x ∈ e := fun x hx => by
    have := hH 1 x hx; rwa [ContinuousMap.HomotopyWith.apply_one] at this
  let G : f₁.HomotopyRel ((⟨fun y => M.gluedHomotopy (1, y), (M.continuous_gluedHomotopy he hφloc).comp (by fun_prop)⟩ : C(X, X)).comp f₁)
      {x | f x ∉ e} :=
    { toFun := fun q => M.gluedHomotopy (q.1, f₁ q.2)
      continuous_toFun := (M.continuous_gluedHomotopy he hφloc).comp (by fun_prop)
      map_zero_left := fun x => M.gluedHomotopy_zero (f₁ x)
      map_one_left := fun _ => rfl
      prop' := fun t x hx => by
        have hfx : f₁ x = f x := (H.fst_eq_snd hx).symm
        change M.gluedHomotopy (t, f₁ x) = f₁ x
        rw [hfx]; exact M.gluedHomotopy_of_not_mem t (f x) hx }
  refine ⟨_, H.trans G, ?_, ?_⟩
  · intro t x hx
    rw [ContinuousMap.HomotopyRel.trans_apply]
    split_ifs with h
    · exact hH _ x hx
    · change M.gluedHomotopy (_, f₁ x) ∈ e
      exact M.gluedHomotopy_mem_cell _ (f₁ x) (hf₁e x hx)
  · intro x hx2
    change M.gluedHomotopy (1, f₁ x) = _ at hx2
    by_cases hfx : f₁ x ∈ e
    · rw [M.gluedHomotopy_of_mem 1 (f₁ x) hfx] at hx2
      have hq : (M.interpolatedPoint (1, ⟨f₁ x, hfx⟩) : EuclideanSpace ℝ (Fin k)) = 0 := by
        have h2 := χ.symm.injective (Subtype.ext hx2)
        exact congrArg Subtype.val h2
      erw [centringData_interpolatedPoint_one] at hq
      have hpp : (p : EuclideanSpace ℝ (Fin k)) -
          piecewiseLinearCutoff (2 * ‖(p : EuclideanSpace ℝ (Fin k))‖) • (p : EuclideanSpace ℝ (Fin k)) = 0 := by
        rw [piecewiseLinearCutoff_eq_one (by linarith), one_smul, sub_self]
      have := sub_piecewiseLinearCutoff_smul_injective (p : EuclideanSpace ℝ (Fin k)) hp (hq.trans hpp.symm)
      apply hmiss x
      have : (⟨f₁ x, hfx⟩ : e) = χ.symm p := by
        rw [← χ.symm_apply_apply ⟨f₁ x, hfx⟩]; congr 1; exact Subtype.ext this
      exact congrArg Subtype.val this
    · rw [M.gluedHomotopy_of_not_mem 1 (f₁ x) hfx] at hx2
      exact hfx (hx2 ▸ (χ.symm _).2)

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
