import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.CollarFromInwardFlow
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.ManifoldInterior
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Equiv

noncomputable section

open Set Function Filter unitInterval
open scoped Topology Manifold ContDiff
open ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W]

namespace BoundaryFlowEmbedding

variable (K : BoundaryFlowEmbedding n W)

def cutoffProfile (s : ℝ) : ℝ := max 0 (1 - 2 * s / K.width)

lemma cutoffProfile_nonneg (s : ℝ) : 0 ≤ K.cutoffProfile s := le_max_left _ _
lemma cutoffProfile_le_one {s : ℝ} (hs : 0 ≤ s) : K.cutoffProfile s ≤ 1 := by
  have hε := K.width_pos
  have : 0 ≤ 2 * s / K.width := by positivity
  exact max_le zero_le_one (by linarith)
lemma cutoffProfile_zero : K.cutoffProfile 0 = 1 := by simp [cutoffProfile]
lemma cutoffProfile_eq_zero_of_half_width_le {s : ℝ} (hs : K.width / 2 ≤ s) : K.cutoffProfile s = 0 :=
  max_eq_left (by have hε := K.width_pos; rw [sub_nonpos, le_div_iff₀ hε]; linarith)
lemma continuous_cutoffProfile : Continuous K.cutoffProfile :=
  continuous_const.max (continuous_const.sub ((continuous_const.mul continuous_id).div_const _))

def pushedHeight (t s : ℝ) : ℝ := s + t * (K.width / 4) * K.cutoffProfile s

lemma pushedHeight_zero_left (s : ℝ) : K.pushedHeight 0 s = s := by simp [pushedHeight]
lemma le_pushedHeight {t s : ℝ} (ht : 0 ≤ t) : s ≤ K.pushedHeight t s := by
  have := K.cutoffProfile_nonneg s; have := K.width_pos
  have : 0 ≤ t * (K.width / 4) * K.cutoffProfile s := by positivity
  unfold pushedHeight; linarith
lemma pushedHeight_pos {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (h : 0 < t ∨ 0 < s) : 0 < K.pushedHeight t s := by
  rcases h with h | h
  · by_cases hs0 : s = 0
    · subst hs0; rw [pushedHeight, K.cutoffProfile_zero]; have := K.width_pos; nlinarith
    · exact lt_of_lt_of_le (lt_of_le_of_ne hs (Ne.symm hs0)) (K.le_pushedHeight ht)
  · exact lt_of_lt_of_le h (K.le_pushedHeight ht)
lemma pushedHeight_lt_width {t s : ℝ} (ht : t ≤ 1) (hs0 : 0 ≤ s) (hs : s < K.width) : K.pushedHeight t s < K.width := by
  have hε := K.width_pos
  unfold pushedHeight
  by_cases h : K.width / 2 ≤ s
  · rw [K.cutoffProfile_eq_zero_of_half_width_le h, mul_zero, add_zero]; exact hs
  · have hb := K.cutoffProfile_le_one hs0
    have : t * (K.width / 4) * K.cutoffProfile s ≤ K.width / 4 := by
      calc t * (K.width / 4) * K.cutoffProfile s ≤ 1 * (K.width / 4) * 1 := by gcongr; exact K.cutoffProfile_nonneg s
        _ = K.width / 4 := by ring
    push Not at h; linarith
lemma pushedHeight_of_half_width_le {t s : ℝ} (hs : K.width / 2 ≤ s) : K.pushedHeight t s = s := by rw [pushedHeight, K.cutoffProfile_eq_zero_of_half_width_le hs, mul_zero, add_zero]
lemma continuous_pushedHeight : Continuous (fun p : ℝ × ℝ => K.pushedHeight p.1 p.2) :=
  continuous_snd.add ((continuous_fst.mul continuous_const).mul (K.continuous_cutoffProfile.comp continuous_snd))

abbrev neighborhood : Set W := boundaryDefiningFunction n ⁻¹' Ico 0 K.width

def coordinates (w : K.neighborhood) : ManifoldBoundary n W × Ico (0 : ℝ) K.width := K.homeomorph.symm w

lemma map_coordinates (w : K.neighborhood) : K.map ((K.coordinates w).1, (K.coordinates w).2) = w := by
  have := K.homeomorph.apply_symm_apply w
  rw [coordinates, ← BoundaryFlowEmbedding.homeomorph_apply_coe, this]

lemma coordinates_snd_eq_boundaryDefiningFunction (w : K.neighborhood) : ((K.coordinates w).2 : ℝ) = boundaryDefiningFunction n (w : W) := by
  have h := K.boundaryDefiningFunction_map (K.coordinates w).1 (K.coordinates w).2 (Ico_subset_Icc_self (K.coordinates w).2.2)
  rw [map_coordinates] at h; exact h.symm

def pushInward (p : I × W) : W :=
  if hw : boundaryDefiningFunction n p.2 < K.width then K.map ((K.coordinates ⟨p.2, boundaryDefiningFunction_nonneg p.2, hw⟩).1,
    K.pushedHeight p.1 ((K.coordinates ⟨p.2, boundaryDefiningFunction_nonneg p.2, hw⟩).2)) else p.2

lemma pushInward_of_lt_width (t : I) {w : W} (hw : boundaryDefiningFunction n w < K.width) :
    K.pushInward (t, w) = K.map ((K.coordinates ⟨w, boundaryDefiningFunction_nonneg w, hw⟩).1, K.pushedHeight t (K.coordinates ⟨w, boundaryDefiningFunction_nonneg w, hw⟩).2) :=
  dif_pos hw

lemma pushInward_of_width_le (t : I) {w : W} (hw : K.width ≤ boundaryDefiningFunction n w) : K.pushInward (t, w) = w := dif_neg (not_lt.2 hw)

lemma pushInward_of_half_width_le (t : I) {w : W} (hw : K.width / 2 ≤ boundaryDefiningFunction n w) : K.pushInward (t, w) = w := by
  by_cases h : boundaryDefiningFunction n w < K.width
  · rw [K.pushInward_of_lt_width t h, K.pushedHeight_of_half_width_le (by rw [coordinates_snd_eq_boundaryDefiningFunction]; exact hw)]
    exact K.map_coordinates ⟨w, boundaryDefiningFunction_nonneg w, h⟩
  · exact K.pushInward_of_width_le t (not_lt.1 h)

lemma pushedHeight_mem_Icc (t : I) (s : Ico (0 : ℝ) K.width) : K.pushedHeight t s ∈ Icc 0 K.width :=
  ⟨s.2.1.trans (K.le_pushedHeight t.2.1), (K.pushedHeight_lt_width t.2.2 s.2.1 s.2.2).le⟩

lemma pushInward_zero (w : W) : K.pushInward (0, w) = w := by
  by_cases h : boundaryDefiningFunction n w < K.width
  · rw [K.pushInward_of_lt_width 0 h]; change K.map (_, K.pushedHeight 0 _) = w; rw [K.pushedHeight_zero_left]
    exact K.map_coordinates ⟨w, boundaryDefiningFunction_nonneg w, h⟩
  · exact K.pushInward_of_width_le 0 (not_lt.1 h)

lemma boundaryDefiningFunction_pushInward_of_lt_width (t : I) {w : W} (hw : boundaryDefiningFunction n w < K.width) :
    boundaryDefiningFunction n (K.pushInward (t, w)) = K.pushedHeight t (boundaryDefiningFunction n w) := by
  rw [K.pushInward_of_lt_width t hw, K.boundaryDefiningFunction_map _ _ (K.pushedHeight_mem_Icc t _), coordinates_snd_eq_boundaryDefiningFunction]

theorem pushInward_mem_interior (t : I) (w : W)
    (h : 0 < (t : ℝ) ∨ w ∈ (modelWithCornersEuclideanHalfSpace (n + 1)).interior W) :
    K.pushInward (t, w) ∈ (modelWithCornersEuclideanHalfSpace (n + 1)).interior W := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, ← boundaryDefiningFunction_pos_iff]
  by_cases hw : boundaryDefiningFunction n w < K.width
  · rw [K.boundaryDefiningFunction_pushInward_of_lt_width t hw]
    refine K.pushedHeight_pos t.2.1 (boundaryDefiningFunction_nonneg w) (h.imp id fun hi => ?_)
    rw [boundaryDefiningFunction_pos_iff, ← mem_compl_iff, ModelWithCorners.compl_boundary]; exact hi
  · rw [K.pushInward_of_width_le t (not_lt.1 hw)]; exact lt_of_lt_of_le K.width_pos (not_lt.1 hw)

theorem continuous_pushInward : Continuous K.pushInward := by
  have hβ : Continuous (boundaryDefiningFunction n : W → ℝ) :=
    (contMDiff_boundaryDefiningFunction (n := n) (W := W)).continuous
  have hU : IsOpen (univ ×ˢ K.neighborhood : Set (I × W)) := isOpen_univ.prod K.isOpen_preimage_Ico
  have hV : IsOpen (univ ×ˢ (boundaryDefiningFunction n ⁻¹' Ioi (K.width / 2)) : Set (I × W)) :=
    isOpen_univ.prod (isOpen_Ioi.preimage hβ)
  have hcover : ∀ p : I × W, p ∈ (univ ×ˢ K.neighborhood : Set (I × W)) ∨
      p ∈ (univ ×ˢ (boundaryDefiningFunction n ⁻¹' Ioi (K.width / 2)) : Set (I × W)) := by
    intro p
    by_cases h : boundaryDefiningFunction n p.2 < K.width
    · exact Or.inl ⟨mem_univ _, boundaryDefiningFunction_nonneg p.2, h⟩
    · exact Or.inr ⟨mem_univ _, by
        have := K.width_pos; change K.width / 2 < boundaryDefiningFunction n p.2; push Not at h; linarith⟩
  have honU : ContinuousOn K.pushInward (univ ×ˢ K.neighborhood) := by
    have hfun : ∀ p : I × W, ∀ hp : p ∈ (univ ×ˢ K.neighborhood : Set (I × W)),
        K.pushInward p = K.map ((K.coordinates ⟨p.2, hp.2⟩).1, K.pushedHeight p.1 (K.coordinates ⟨p.2, hp.2⟩).2) := fun p hp =>
      K.pushInward_of_lt_width p.1 hp.2.2
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun p : (univ ×ˢ K.neighborhood : Set (I × W)) => K.pushInward p.1)
    have : (fun p : (univ ×ˢ K.neighborhood : Set (I × W)) => K.pushInward p.1) =
        fun p => K.map ((K.coordinates ⟨p.1.2, p.2.2⟩).1, K.pushedHeight p.1.1 (K.coordinates ⟨p.1.2, p.2.2⟩).2) := by
      funext p; exact hfun p.1 p.2
    rw [this]
    have hco : Continuous fun p : (univ ×ˢ K.neighborhood : Set (I × W)) => K.coordinates ⟨p.1.2, p.2.2⟩ :=
      K.homeomorph.symm.continuous.comp (by fun_prop)
    refine K.continuousOn_map.comp_continuous ?_ fun p => ⟨mem_univ _, K.pushedHeight_mem_Icc p.1.1 _⟩
    exact (continuous_fst.comp hco).prodMk (K.continuous_pushedHeight.comp ((continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val)).prodMk (continuous_subtype_val.comp (continuous_snd.comp hco))))
  have honV : ContinuousOn K.pushInward (univ ×ˢ (boundaryDefiningFunction n ⁻¹' Ioi (K.width / 2))) :=
    (continuous_snd.continuousOn).congr fun p hp => K.pushInward_of_half_width_le p.1 (le_of_lt hp.2)
  rw [continuous_iff_continuousAt]
  intro p
  rcases hcover p with hp | hp
  · exact honU.continuousAt (hU.mem_nhds hp)
  · exact honV.continuousAt (hV.mem_nhds hp)

end BoundaryFlowEmbedding

section

variable (n W)

def interiorHomotopyEquiv : ContinuousMap.HomotopyEquiv (ManifoldInterior n W) W :=
  let K : BoundaryFlowEmbedding n W := (nonempty_collar (n := n) (W := W)).some
  { toFun := ⟨Subtype.val, continuous_subtype_val⟩
    invFun := ⟨fun w => ⟨K.pushInward (1, w), K.pushInward_mem_interior 1 w (Or.inl (by norm_num))⟩,
      (K.continuous_pushInward.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
    left_inv := ContinuousMap.Homotopic.symm ⟨{
      toFun := fun p => ⟨K.pushInward (p.1, p.2.1), K.pushInward_mem_interior p.1 p.2.1 (Or.inr p.2.2)⟩
      continuous_toFun := (K.continuous_pushInward.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (K.pushInward_zero x.1)
      map_one_left := fun x => rfl }⟩
    right_inv := ContinuousMap.Homotopic.symm ⟨{
      toFun := fun p => K.pushInward (p.1, p.2)
      continuous_toFun := K.continuous_pushInward
      map_zero_left := fun w => K.pushInward_zero w
      map_one_left := fun w => rfl }⟩ }

instance instSimplyConnectedSpaceManifoldInterior [SimplyConnectedSpace W] : SimplyConnectedSpace (ManifoldInterior n W) :=
  (interiorHomotopyEquiv n W).simplyConnectedSpace

end

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar
