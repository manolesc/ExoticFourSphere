import MonopoleEquations.QuotientGluingModel.NormalizedGluingMaps
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.FoldMapLocalBranches

variable (g : GluingData)

lemma strictMono_areaCoord : StrictMono g.areaCoord := strictMono_of_deriv_pos g.deriv_areaCoord_pos
lemma continuous_areaCoord : Continuous g.areaCoord := g.contDiff_areaCoord.continuous

lemma depth_pos : 0 < g.depth := by
  by_contra h; push Not at h
  have := (strictMono_areaCoord g).monotone (show 0 + g.depth ≤ 0 by linarith)
  rw [g.areaCoord_add_depth] at this; linarith

lemma areaCoord_add_int_mul_depth (s : ℝ) (m : ℤ) : g.areaCoord (s + m * g.depth) = g.areaCoord s + m := by
  refine Int.induction_on m (by simp) (fun i ih => ?_) (fun i ih => ?_)
  · push_cast at ih ⊢
    rw [show s + ((i : ℝ) + 1) * g.depth = s + i * g.depth + g.depth by ring, g.areaCoord_add_depth, ih]; ring
  · push_cast at ih ⊢
    have := g.areaCoord_add_depth (s + (-(i : ℝ) - 1) * g.depth)
    rw [show s + (-(i : ℝ) - 1) * g.depth + g.depth = s + -(i : ℝ) * g.depth by ring, ih] at this
    linarith

lemma areaCoord_depth_div_two : g.areaCoord (g.depth / 2) = 1 / 2 := by
  have h := g.areaCoord_add_depth (-(g.depth / 2))
  rw [g.areaCoord_neg, show -(g.depth / 2) + g.depth = g.depth / 2 by ring] at h; linarith

lemma surjective_areaCoord : Function.Surjective g.areaCoord := by
  intro y
  have hL := depth_pos g
  have hy : |y - round y| ≤ 1 / 2 := abs_sub_round y
  have hmem : y - round y ∈ Icc (g.areaCoord (-(g.depth / 2))) (g.areaCoord (g.depth / 2)) := by
    rw [g.areaCoord_neg, areaCoord_depth_div_two]; constructor <;> linarith [(abs_le.mp hy).1, (abs_le.mp hy).2]
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (by linarith : -(g.depth / 2) ≤ g.depth / 2)
    (continuous_areaCoord g).continuousOn hmem
  exact ⟨s + (round y : ℤ) * g.depth, by rw [areaCoord_add_int_mul_depth, hs]; ring⟩

def areaCoordHomeomorph : ℝ ≃ₜ ℝ := ((strictMono_areaCoord g).orderIsoOfSurjective g.areaCoord (surjective_areaCoord g)).toHomeomorph

lemma areaCoordHomeomorph_apply (x : ℝ) : areaCoordHomeomorph g x = g.areaCoord x := rfl

lemma areaCoord_areaCoordHomeomorph_symm (y : ℝ) : g.areaCoord ((areaCoordHomeomorph g).symm y) = y := (areaCoordHomeomorph g).apply_symm_apply y

lemma areaCoordHomeomorph_symm_eq_of_areaCoord_eq {y x : ℝ} (h : g.areaCoord x = y) : (areaCoordHomeomorph g).symm y = x := by
  rw [Homeomorph.symm_apply_eq]; exact h.symm

lemma contDiff_areaCoordHomeomorph_symm : ContDiff ℝ ∞ (areaCoordHomeomorph g).symm :=
  (areaCoordHomeomorph g).contDiff_symm_deriv (f' := deriv g.areaCoord) (fun x => (g.deriv_areaCoord_pos x).ne')
    (fun x => ((g.contDiff_areaCoord.differentiable (by simp)).differentiableAt).hasDerivAt) g.contDiff_areaCoord

lemma eq_add_int_mul_depth_of_areaCoord_eq_add {x x' : ℝ} {m : ℤ} (h : g.areaCoord x' = g.areaCoord x + m) : x' = x + m * g.depth :=
  (strictMono_areaCoord g).injective (by rw [h, areaCoord_add_int_mul_depth])

lemma abs_le_depth_div_two_of_abs_areaCoord_le {x : ℝ} (h : |g.areaCoord x| ≤ 1 / 2) : |x| ≤ g.depth / 2 := by
  rw [abs_le] at h ⊢
  constructor
  · by_contra hc; push Not at hc
    have := (strictMono_areaCoord g) hc; rw [g.areaCoord_neg, areaCoord_depth_div_two] at this; linarith
  · by_contra hc; push Not at hc
    have := (strictMono_areaCoord g) hc; rw [areaCoord_depth_div_two] at this; linarith

lemma depth_heightUnit_expNegDepth_spec (hP : g.CutoffProfileProperties) : 100000 ≤ g.depth ∧ 100 ≤ g.heightUnit ∧ g.heightUnit = g.depth / 1000 ∧ g.expNegDepth = Real.exp (-g.depth) :=
  ⟨hP.depth_ge, by unfold GluingData.heightUnit; linarith [hP.depth_ge], rfl, rfl⟩

lemma mem_tubeStrip_horizontalDeck_iff {p : ComplexTwoSpace} : p ∈ g.tubeStrip .horizontalDeck 1 ↔
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 ∧ -1 < g.scaledLogNorm p.1 ∧ g.scaledLogNorm p.1 < 1 ∧
    -1 < g.scaledLogNorm p.2 + 500 ∧ -1 < 500 - g.scaledLogNorm p.2 ∧ -1 < g.scaledLogNorm (localCoordAtOne p.2) + 1000 := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_⟩
    · simpa [neighborLogRadius, GluingData.neighborOffset] using (h6 0).1
    · simpa [neighborLogRadius, GluingData.neighborOffset] using (h6 1).1
    · simpa [neighborLogRadius, GluingData.neighborOffset] using (h6 2).1
  · rintro ⟨h1, h2, h3, h4, h5, a, b, c⟩
    refine ⟨h1, h2, h3, h4, h5, fun j => ?_⟩
    fin_cases j
    · exact ⟨by simpa [neighborLogRadius, GluingData.neighborOffset] using a, by norm_num [logCellCoords]⟩
    · exact ⟨by simp [neighborLogRadius, GluingData.neighborOffset]; linarith, by norm_num [logCellCoords]⟩
    · exact ⟨by simpa [neighborLogRadius, GluingData.neighborOffset] using c, by norm_num [logCellCoords]⟩

lemma logNorm_exp (s θ : ℝ) : logNorm (exp (s + θ * I)) = s := by
  unfold logNorm; rw [Complex.norm_exp]; simp

lemma abs_lt_of_mem_tubeStrip_of_eq_exp (hP : g.CutoffProfileProperties) {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .horizontalDeck 1) {s θ : ℝ}
    (h : p.2 = exp (s + θ * I)) : |s| < g.depth / 2 + g.heightUnit := by
  obtain ⟨-, -, -, -, -, a, b, -⟩ := (mem_tubeStrip_horizontalDeck_iff g).mp hp
  obtain ⟨-, hr, hr0, -⟩ := depth_heightUnit_expNegDepth_spec g hP
  unfold GluingData.scaledLogNorm at a b
  rw [h, logNorm_exp] at a b
  have hr' : 0 < g.heightUnit := by linarith
  have e1 : -501 * g.heightUnit < s := by
    have := (lt_div_iff₀ hr').mp (show -501 < s / g.heightUnit by linarith); linarith
  have e2 : s < 501 * g.heightUnit := by
    have := (div_lt_iff₀ hr').mp (show s / g.heightUnit < 501 by linarith); linarith
  rw [abs_lt]; constructor <;> linarith

lemma norm_localCoordAtOne_conj_inv {w : ℂ} (hw : w ≠ 0) : ‖localCoordAtOne (conj w)⁻¹‖ = ‖localCoordAtOne w‖ := by
  have hz : conj w ≠ 0 := by simpa using hw
  have h1 : localCoordAtOne (conj w)⁻¹ = -localCoordAtOne (conj w) := by
    unfold localCoordAtOne
    by_cases h : conj w + 1 = 0
    · have : conj w = -1 := by linear_combination h
      rw [this]; norm_num
    · have h' : (conj w)⁻¹ + 1 ≠ 0 := by
        intro h''; apply h
        have := congrArg (· * conj w) h''
        simp only [add_mul, inv_mul_cancel₀ hz, one_mul, zero_mul] at this
        linear_combination this
      rw [eq_neg_iff_add_eq_zero, div_add_div _ _ h' h, div_eq_zero_iff]; left
      linear_combination 4 * mul_inv_cancel₀ hz
  have h2 : localCoordAtOne (conj w) = conj (localCoordAtOne w) := by simp [localCoordAtOne, map_div₀, map_ofNat]
  rw [h1, norm_neg, h2, Complex.norm_conj]

lemma two_ninths_le_norm_localCoordAtOne {w : ℂ} (hw : 1 / 4 ≤ ‖w - 1‖) (hm : w ≠ -1) : 2 / 9 ≤ ‖localCoordAtOne w‖ := by
  have hp : 0 < ‖w + 1‖ := norm_pos_iff.mpr (by intro h; apply hm; linear_combination h)
  have ht : ‖w + 1‖ ≤ ‖w - 1‖ + 2 := by
    calc ‖w + 1‖ = ‖(w - 1) + 2‖ := by ring_nf
      _ ≤ ‖w - 1‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ = ‖w - 1‖ + 2 := by norm_num
  unfold localCoordAtOne
  rw [norm_div, norm_mul, le_div_iff₀ hp]
  norm_num
  nlinarith

lemma neg_one_lt_scaledLogNorm_localCoordAtOne_add (hP : g.CutoffProfileProperties) {w : ℂ} (hw : 1 / 4 ≤ ‖w - 1‖) :
    -1 < g.scaledLogNorm (localCoordAtOne w) + 1000 := by
  obtain ⟨-, hr, -, -⟩ := depth_heightUnit_expNegDepth_spec g hP
  have hr' : 0 < g.heightUnit := by linarith
  have hlow : -4 < logNorm (localCoordAtOne w) := by
    by_cases hm : w = -1
    · subst hm; unfold logNorm localCoordAtOne; norm_num
    have h1 := two_ninths_le_norm_localCoordAtOne hw hm
    have h2 : Real.log (2 / 9) ≤ logNorm (localCoordAtOne w) := Real.log_le_log (by norm_num) h1
    have h3 : Real.log (9 / 2) ≤ 9 / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h4 : Real.log (2 / 9) = - Real.log (9 / 2) := by
      rw [show (2 : ℝ) / 9 = (9 / 2)⁻¹ by norm_num, Real.log_inv]
    linarith
  unfold GluingData.scaledLogNorm
  have : -1 < logNorm (localCoordAtOne w) / g.heightUnit := by
    rw [lt_div_iff₀ hr']; linarith
  linarith

end MonopoleEquations.FoldMapLocalBranches
