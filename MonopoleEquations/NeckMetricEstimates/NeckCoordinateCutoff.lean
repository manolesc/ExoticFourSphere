import MonopoleEquations.NeckMetricEstimates.ParametricMonotoneInverse
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
open scoped ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace NeckCoordinateCutoff

def smoothCutoff (y : ℝ) : ℝ := Real.smoothTransition ((3 / 4 - y) * 2)

theorem contDiff_smoothCutoff : ContDiff ℝ ∞ smoothCutoff :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_const.sub contDiff_id).mul contDiff_const)

theorem smoothCutoff_eq_one_of_le {y : ℝ} (h : y ≤ 1 / 4) : smoothCutoff y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem smoothCutoff_eq_zero_of_le {y : ℝ} (h : 3 / 4 ≤ y) : smoothCutoff y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem smoothCutoff_pos_of_lt {y : ℝ} (h : y < 3 / 4) : 0 < smoothCutoff y :=
  Real.smoothTransition.pos_of_pos (by linarith)

theorem smoothCutoff_nonneg (y : ℝ) : 0 ≤ smoothCutoff y := Real.smoothTransition.nonneg _

theorem antitone_smoothCutoff : Antitone smoothCutoff := fun x y hxy =>
  Real.smoothTransition.monotone (by linarith)

theorem nonpos_of_hasDerivAt_of_antitone {g : ℝ → ℝ} (hg : Antitone g) {g' x : ℝ} (h : HasDerivAt g g' x) :
    g' ≤ 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at h
  refine le_of_tendsto h (eventually_nhdsWithin_of_forall fun y hy => ?_)
  rw [slope_def_field]
  rcases lt_or_gt_of_ne (show y ≠ x from hy) with hl | hl
  · exact div_nonpos_of_nonneg_of_nonpos (by linarith [hg hl.le]) (by linarith) |>.trans_eq' rfl
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith [hg hl.le]) (by linarith)

theorem hasDerivAt_smoothCutoff (y : ℝ) : HasDerivAt smoothCutoff (deriv smoothCutoff y) y :=
  (contDiff_smoothCutoff.differentiable (by simp) y).hasDerivAt

theorem deriv_smoothCutoff_nonpos (y : ℝ) : deriv smoothCutoff y ≤ 0 :=
  nonpos_of_hasDerivAt_of_antitone antitone_smoothCutoff (hasDerivAt_smoothCutoff y)

def neckCoordinate (y : ℝ) : ℝ := smoothCutoff (1 - y) / (1 - y) - smoothCutoff y / y

theorem hasDerivAt_neckCoordinate {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt neckCoordinate ((smoothCutoff (1 - y) - deriv smoothCutoff (1 - y) * (1 - y)) / (1 - y) ^ 2 +
      (smoothCutoff y - deriv smoothCutoff y * y) / y ^ 2) y := by
  have h0 : y ≠ 0 := hy.1.ne'
  have h1 : 1 - y ≠ 0 := by linarith [hy.2]
  have hs : HasDerivAt (fun x : ℝ => 1 - x) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub 1
  have ha : HasDerivAt (fun x => smoothCutoff (1 - x)) (deriv smoothCutoff (1 - y) * -1) y :=
    (hasDerivAt_smoothCutoff (1 - y)).comp y hs
  have hb := (ha.div hs h1).sub ((hasDerivAt_smoothCutoff y).div (hasDerivAt_id y) h0)
  have e : neckCoordinate = ((fun x => smoothCutoff (1 - x)) / fun x => 1 - x) - smoothCutoff / id := by funext x; rfl
  rw [e]
  refine hb.congr_deriv ?_
  simp only [id]
  field_simp
  ring

theorem deriv_neckCoordinate_pos {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : 0 < deriv neckCoordinate y := by
  rw [(hasDerivAt_neckCoordinate hy).deriv]
  have h0 : 0 < y := hy.1
  have h1 : 0 < 1 - y := by linarith [hy.2]
  have a1 : 0 ≤ smoothCutoff (1 - y) - deriv smoothCutoff (1 - y) * (1 - y) := by
    nlinarith [smoothCutoff_nonneg (1 - y), deriv_smoothCutoff_nonpos (1 - y)]
  have a0 : 0 ≤ smoothCutoff y - deriv smoothCutoff y * y := by
    nlinarith [smoothCutoff_nonneg y, deriv_smoothCutoff_nonpos y]
  rcases lt_or_ge y (3 / 4) with h | h
  · have : 0 < smoothCutoff y - deriv smoothCutoff y * y := by nlinarith [smoothCutoff_pos_of_lt h, deriv_smoothCutoff_nonpos y]
    exact add_pos_of_nonneg_of_pos (div_nonneg a1 (by positivity)) (div_pos this (by positivity))
  · have : 0 < smoothCutoff (1 - y) - deriv smoothCutoff (1 - y) * (1 - y) := by
      nlinarith [smoothCutoff_pos_of_lt (show 1 - y < 3 / 4 by linarith), deriv_smoothCutoff_nonpos (1 - y)]
    exact add_pos_of_pos_of_nonneg (div_pos this (by positivity)) (div_nonneg a0 (by positivity))

theorem contDiffOn_neckCoordinate : ContDiffOn ℝ ∞ neckCoordinate (Ioo 0 1) := by
  have hs : ContDiff ℝ ∞ (fun y : ℝ => 1 - y) := contDiff_const.sub contDiff_id
  have h1 : ContDiffOn ℝ ∞ (fun y : ℝ => smoothCutoff (1 - y) / (1 - y)) (Ioo 0 1) :=
    (contDiff_smoothCutoff.comp hs).contDiffOn.div hs.contDiffOn
      (fun y hy => by show (1 : ℝ) - y ≠ 0; intro h; linarith [hy.2])
  have h2 : ContDiffOn ℝ ∞ (fun y : ℝ => smoothCutoff y / y) (Ioo 0 1) :=
    contDiff_smoothCutoff.contDiffOn.div contDiff_id.contDiffOn
      (fun y hy => by show y ≠ 0; exact hy.1.ne')
  exact h1.sub h2

theorem strictMonoOn_neckCoordinate : StrictMonoOn neckCoordinate (Ioo 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Ioo 0 1) contDiffOn_neckCoordinate.continuousOn
    (by rw [interior_Ioo]; exact fun y hy => deriv_neckCoordinate_pos hy)

theorem neckCoordinate_one_sub (y : ℝ) : neckCoordinate (1 - y) = -neckCoordinate y := by
  unfold neckCoordinate; rw [sub_sub_cancel]; ring

theorem neckCoordinate_eq_neg_inv_of_le (y : ℝ) (_h0 : 0 < y) (h : y ≤ 1 / 4) : neckCoordinate y = -1 / y := by
  unfold neckCoordinate; rw [smoothCutoff_eq_zero_of_le (by linarith), smoothCutoff_eq_one_of_le h]; ring

theorem exists_mem_Ioo_neckCoordinate_eq (t : ℝ) : ∃ y ∈ Ioo (0 : ℝ) 1, neckCoordinate y = t := by
  have hp : 0 < |t| + 4 := by positivity
  set e : ℝ := 1 / (|t| + 4) with he
  have he0 : 0 < e := by positivity
  have he4 : e ≤ 1 / 4 := by
    rw [he]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [abs_nonneg t])
  have hGe : neckCoordinate e = -(|t| + 4) := by
    rw [neckCoordinate_eq_neg_inv_of_le e he0 he4, he]; field_simp
  have hG1e : neckCoordinate (1 - e) = |t| + 4 := by rw [neckCoordinate_one_sub, hGe]; ring
  have hsub : Icc e (1 - e) ⊆ Ioo 0 1 := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨y, hy, hyt⟩ := intermediate_value_Icc (show e ≤ 1 - e by linarith)
    (contDiffOn_neckCoordinate.continuousOn.mono hsub)
    (show t ∈ Icc (neckCoordinate e) (neckCoordinate (1 - e)) from
      ⟨by rw [hGe]; linarith [neg_abs_le t], by rw [hG1e]; linarith [le_abs_self t]⟩)
  exact ⟨y, hsub hy, hyt⟩

end NeckCoordinateCutoff

open NeckCoordinateCutoff in
theorem exists_neckCoordinate : ExistsNeckCoordinate := by
  obtain ⟨g, -, hg, hgx⟩ := existsSmoothParametricInverse_holds (E := ℝ) univ (fun _ => 0) (fun _ => 1)
    (fun q => neckCoordinate q.2) isOpen_univ continuousOn_const continuousOn_const
    (contDiffOn_neckCoordinate.comp contDiff_snd.contDiffOn (fun q hq => ⟨hq.2.1, hq.2.2⟩))
    (fun p _ x hx => by show 0 < deriv neckCoordinate x; exact deriv_neckCoordinate_pos hx)
  have hgx' : ∀ x ∈ Ioo (0 : ℝ) 1, g (0, neckCoordinate x) = x := fun x hx => hgx 0 trivial x hx
  have hV : {q : ℝ × ℝ | q.1 ∈ univ ∧ ∃ x ∈ Ioo ((fun _ => (0 : ℝ)) q.1) ((fun _ => (1 : ℝ)) q.1),
      (fun q : ℝ × ℝ => neckCoordinate q.2) (q.1, x) = q.2} = univ := by
    refine eq_univ_of_forall fun q => ?_
    obtain ⟨y, hy, h⟩ := exists_mem_Ioo_neckCoordinate_eq q.2
    exact ⟨trivial, y, hy, h⟩
  rw [hV] at hg
  have hGi : ∀ t, ∃ y ∈ Ioo (0 : ℝ) 1, neckCoordinate y = t ∧ g (0, t) = y := fun t => by
    obtain ⟨y, hy, h⟩ := exists_mem_Ioo_neckCoordinate_eq t
    exact ⟨y, hy, h, by rw [← h]; exact hgx' y hy⟩
  refine ⟨neckCoordinate, fun t => g (0, t), ⟨contDiffOn_neckCoordinate, fun y hy => deriv_neckCoordinate_pos hy, strictMonoOn_neckCoordinate, neckCoordinate_one_sub, neckCoordinate_eq_neg_inv_of_le,
    (contDiffOn_univ.1 hg).comp (contDiff_const.prodMk contDiff_id), ?_, hgx', ?_, ?_, ?_⟩⟩
  · intro t; obtain ⟨y, hy, -, h⟩ := hGi t; rw [h]; exact hy
  · intro t; obtain ⟨y, -, h1, h⟩ := hGi t; rw [h, h1]
  · intro t
    obtain ⟨y, hy, h1, h⟩ := hGi t
    have hy' : 1 - y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    show g (0, -t) = 1 - g (0, t)
    rw [h, ← h1, ← neckCoordinate_one_sub, hgx' _ hy']
  · intro t ht
    have hy : -1 / t ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · exact div_pos_of_neg_of_neg (by norm_num) (by linarith)
      · rw [div_lt_one_of_neg (by linarith)]; linarith
    have hy4 : -1 / t ≤ 1 / 4 := by
      rw [div_le_iff_of_neg (by linarith)]; linarith
    have hG : neckCoordinate (-1 / t) = t := by
      rw [neckCoordinate_eq_neg_inv_of_le _ hy.1 hy4]; field_simp
    show g (0, t) = -1 / t
    conv_lhs => rw [← hG]
    exact hgx' _ hy

instance instFactExistsNeckCoordinate : Fact ExistsNeckCoordinate := ⟨exists_neckCoordinate⟩

end MonopoleEquations
