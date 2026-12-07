import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.PartialSumsOfSquares
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Filter Function Topology

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

variable {d : ℕ}

variable (k : ℕ)

lemma sumSqFrom_eq_zero_iff (y : Fin d → ℝ) : sumSqFrom k y = 0 ↔ ∀ i : Fin d, k ≤ (i : ℕ) → y i = 0 := by
  unfold sumSqFrom
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => by split_ifs <;> positivity]
  refine ⟨fun h i hi => ?_, fun h i _ => ?_⟩
  · have := h i (Finset.mem_univ i)
    simpa [not_lt.2 hi] using this
  · split_ifs with hik
    · rfl
    · rw [h i (not_lt.1 hik)]; ring

def indexQuadraticForm (y : Fin d → ℝ) : ℝ := -sumSqBelow k y + sumSqFrom k y

def modifiedIndexQuadraticForm (μ : ℝ → ℝ) (y : Fin d → ℝ) : ℝ := -sumSqBelow k y + sumSqFrom k y - μ (sumSqBelow k y + 2 * sumSqFrom k y)

def quadraticFormSublevelSet (ε : ℝ) : Set (Fin d → ℝ) := {y | indexQuadraticForm k y ≤ -ε}

def modifiedSublevelSet (ε : ℝ) (μ : ℝ → ℝ) : Set (Fin d → ℝ) := {y | modifiedIndexQuadraticForm k μ y ≤ -ε}

def descendingCell (ε : ℝ) : Set (Fin d → ℝ) := {y | (∀ i : Fin d, k ≤ (i : ℕ) → y i = 0) ∧ sumSqBelow k y ≤ ε}

variable (ε : ℝ) (μ : ℝ → ℝ)

@[simp] lemma mem_quadraticFormSublevelSet (y : Fin d → ℝ) : y ∈ quadraticFormSublevelSet k ε ↔ -sumSqBelow k y + sumSqFrom k y ≤ -ε := Iff.rfl

@[simp] lemma mem_modifiedSublevelSet (y : Fin d → ℝ) :
    y ∈ modifiedSublevelSet k ε μ ↔ -sumSqBelow k y + sumSqFrom k y - μ (sumSqBelow k y + 2 * sumSqFrom k y) ≤ -ε := Iff.rfl

@[simp] lemma mem_descendingCell (y : Fin d → ℝ) :
    y ∈ descendingCell k ε ↔ (∀ i : Fin d, k ≤ (i : ℕ) → y i = 0) ∧ sumSqBelow k y ≤ ε := Iff.rfl

lemma isClosed_descendingCell : IsClosed (descendingCell (d := d) k ε) := by
  have : descendingCell (d := d) k ε
      = (⋂ i : Fin d, ⋂ (_ : k ≤ (i : ℕ)), {y | y i = 0}) ∩ {y | sumSqBelow k y ≤ ε} := by
    ext y; simp [descendingCell]
  rw [this]
  exact (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (continuous_apply i)
    continuous_const).inter (isClosed_le (continuous_sumSqBelow k) continuous_const)

lemma sublevelSet_subset_modifiedSublevelSet (hμ : ∀ r, 0 ≤ μ r) : quadraticFormSublevelSet k ε ⊆ modifiedSublevelSet (d := d) k ε μ := by
  intro y hy
  rw [mem_modifiedSublevelSet]; rw [mem_quadraticFormSublevelSet] at hy
  linarith [hμ (sumSqBelow k y + 2 * sumSqFrom k y)]

lemma descendingCell_subset_modifiedSublevelSet (hμ0 : ε ≤ μ 0) (hmono : Monotone fun r => r + μ r) :
    descendingCell k ε ⊆ modifiedSublevelSet (d := d) k ε μ := by
  intro y hy
  rw [mem_descendingCell] at hy
  have hη : sumSqFrom k y = 0 := (sumSqFrom_eq_zero_iff k y).2 hy.1
  rw [mem_modifiedSublevelSet, hη]
  have h := hmono (sumSqBelow_nonneg k y)
  simp only [zero_add] at h
  simp only [mul_zero, add_zero]
  linarith

lemma sublevelSet_union_descendingCell_subset_modifiedSublevelSet (hμ : ∀ r, 0 ≤ μ r) (hμ0 : ε ≤ μ 0)
    (hmono : Monotone fun r => r + μ r) : quadraticFormSublevelSet k ε ∪ descendingCell k ε ⊆ modifiedSublevelSet (d := d) k ε μ :=
  union_subset (sublevelSet_subset_modifiedSublevelSet k ε μ hμ) (descendingCell_subset_modifiedSublevelSet k ε μ hμ0 hmono)

def retractedSumSqFrom (y : Fin d → ℝ) : ℝ := min (sumSqFrom k y) (max 0 (sumSqBelow k y - ε))

def retractionScale (y : Fin d → ℝ) : ℝ := √(retractedSumSqFrom k ε y / sumSqFrom k y)

def handleDeformation (t : ℝ) (y : Fin d → ℝ) : Fin d → ℝ :=
  fun i => if (i : ℕ) < k then y i else ((1 - t) + t * retractionScale k ε y) * y i

lemma retractedSumSqFrom_nonneg (y : Fin d → ℝ) : 0 ≤ retractedSumSqFrom k ε y :=
  le_min (sumSqFrom_nonneg k y) (le_max_left _ _)

lemma retractedSumSqFrom_le_sumSqFrom (y : Fin d → ℝ) : retractedSumSqFrom k ε y ≤ sumSqFrom k y := min_le_left _ _

lemma continuous_retractedSumSqFrom : Continuous (retractedSumSqFrom (d := d) k ε) :=
  (continuous_sumSqFrom k).min (continuous_const.max ((continuous_sumSqBelow k).sub continuous_const))

lemma retractionScale_nonneg (y : Fin d → ℝ) : 0 ≤ retractionScale k ε y := Real.sqrt_nonneg _

lemma retractionScale_le_one (y : Fin d → ℝ) : retractionScale k ε y ≤ 1 := by
  rw [retractionScale, Real.sqrt_le_one]
  rcases (sumSqFrom_nonneg k y).eq_or_lt with h | h
  · rw [← h, div_zero]; exact zero_le_one
  · rw [div_le_one h]; exact retractedSumSqFrom_le_sumSqFrom k ε y

lemma retractionScale_sq_mul_sumSqFrom (y : Fin d → ℝ) :
    retractionScale k ε y ^ 2 * sumSqFrom k y = retractedSumSqFrom k ε y := by
  rw [retractionScale, Real.sq_sqrt (div_nonneg (retractedSumSqFrom_nonneg k ε y) (sumSqFrom_nonneg k y))]
  rcases (sumSqFrom_nonneg k y).eq_or_lt with h | h
  · have : retractedSumSqFrom k ε y = 0 :=
      le_antisymm (h ▸ retractedSumSqFrom_le_sumSqFrom k ε y) (retractedSumSqFrom_nonneg k ε y)
    rw [← h, this]; ring
  · field_simp

@[simp] lemma handleDeformation_apply_of_lt (t : ℝ) (y : Fin d → ℝ) {i : Fin d} (hi : (i : ℕ) < k) :
    handleDeformation k ε t y i = y i := by simp [handleDeformation, hi]

@[simp] lemma handleDeformation_apply_of_le (t : ℝ) (y : Fin d → ℝ) {i : Fin d} (hi : k ≤ (i : ℕ)) :
    handleDeformation k ε t y i = ((1 - t) + t * retractionScale k ε y) * y i := by
  simp [handleDeformation, not_lt.2 hi]

lemma sumSqBelow_handleDeformation (t : ℝ) (y : Fin d → ℝ) : sumSqBelow k (handleDeformation k ε t y) = sumSqBelow k y := by
  unfold sumSqBelow
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [handleDeformation_apply_of_lt k ε t y hi]
  · rfl

lemma sumSqFrom_handleDeformation (t : ℝ) (y : Fin d → ℝ) :
    sumSqFrom k (handleDeformation k ε t y) = ((1 - t) + t * retractionScale k ε y) ^ 2 * sumSqFrom k y := by
  unfold sumSqFrom
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · ring
  · rw [handleDeformation_apply_of_le k ε t y (not_lt.1 hi)]; ring

@[simp] lemma handleDeformation_zero (y : Fin d → ℝ) : handleDeformation k ε 0 y = y := by
  ext i; unfold handleDeformation; split_ifs <;> simp

lemma one_sub_add_mul_retractionScale_mem_Icc {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (y : Fin d → ℝ) :
    (1 - t) + t * retractionScale k ε y ∈ Icc (0:ℝ) 1 := by
  constructor
  · nlinarith [ht.1, ht.2, retractionScale_nonneg k ε y]
  · nlinarith [ht.1, ht.2, retractionScale_le_one k ε y]

lemma modifiedIndexQuadraticForm_le_of_sumSqFrom_le (hanti : Antitone μ) {y y' : Fin d → ℝ}
    (hξ : sumSqBelow k y' = sumSqBelow k y) (hη : sumSqFrom k y' ≤ sumSqFrom k y) : modifiedIndexQuadraticForm k μ y' ≤ modifiedIndexQuadraticForm k μ y := by
  unfold modifiedIndexQuadraticForm
  have := hanti (show sumSqBelow k y + 2 * sumSqFrom k y' ≤ sumSqBelow k y + 2 * sumSqFrom k y by linarith)
  rw [hξ]; linarith

lemma handleDeformation_mem_modifiedSublevelSet (hanti : Antitone μ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {y : Fin d → ℝ} (hy : y ∈ modifiedSublevelSet k ε μ) : handleDeformation k ε t y ∈ modifiedSublevelSet k ε μ := by
  have hm := one_sub_add_mul_retractionScale_mem_Icc k ε ht y
  refine le_trans (modifiedIndexQuadraticForm_le_of_sumSqFrom_le k μ hanti (sumSqBelow_handleDeformation k ε t y) ?_) hy
  rw [sumSqFrom_handleDeformation]
  have h1 : ((1 - t) + t * retractionScale k ε y) ^ 2 ≤ 1 := by nlinarith [hm.1, hm.2]
  nlinarith [sumSqFrom_nonneg k y]

lemma handleDeformation_one_mem_sublevelSet_union_descendingCell (y : Fin d → ℝ) : handleDeformation k ε 1 y ∈ quadraticFormSublevelSet k ε ∪ descendingCell k ε := by
  have hη : sumSqFrom k (handleDeformation k ε 1 y) = retractedSumSqFrom k ε y := by
    rw [sumSqFrom_handleDeformation, ← retractionScale_sq_mul_sumSqFrom k ε y]; ring
  have hξ := sumSqBelow_handleDeformation k ε 1 y
  by_cases hc : sumSqBelow k y ≤ ε
  · right
    refine ⟨(sumSqFrom_eq_zero_iff k _).1 ?_, by rw [hξ]; exact hc⟩
    rw [hη, retractedSumSqFrom, max_eq_left (sub_nonpos.2 hc)]
    exact le_antisymm (min_le_right _ _) (le_min (sumSqFrom_nonneg k y) le_rfl)
  · left
    have hc' : ε < sumSqBelow k y := lt_of_not_ge hc
    rw [mem_quadraticFormSublevelSet, hξ, hη, retractedSumSqFrom, max_eq_right (sub_nonneg.2 hc'.le)]
    linarith [min_le_right (sumSqFrom k y) (sumSqBelow k y - ε)]

lemma handleDeformation_eq_self (t : ℝ) {y : Fin d → ℝ} (hy : y ∈ quadraticFormSublevelSet k ε ∪ descendingCell k ε) :
    handleDeformation k ε t y = y := by
  ext i
  by_cases hi : (i : ℕ) < k
  · exact handleDeformation_apply_of_lt k ε t y hi
  rw [handleDeformation_apply_of_le k ε t y (not_lt.1 hi)]
  rcases (sumSqFrom_nonneg k y).eq_or_lt with h0 | hpos
  · rw [(sumSqFrom_eq_zero_iff k y).1 h0.symm i (not_lt.1 hi), mul_zero]
  · rcases hy with hy | hy
    · have hlam : retractedSumSqFrom k ε y = sumSqFrom k y := by
        rw [mem_quadraticFormSublevelSet] at hy
        rw [retractedSumSqFrom, max_eq_right (by linarith [sumSqFrom_nonneg k y] : (0:ℝ) ≤ sumSqBelow k y - ε)]
        exact min_eq_left (by linarith)
      have : retractionScale k ε y = 1 := by
        rw [retractionScale, hlam, div_self hpos.ne', Real.sqrt_one]
      rw [this]; ring
    · exact absurd ((sumSqFrom_eq_zero_iff k y).2 hy.1) hpos.ne'

lemma abs_retractionScale_mul_le (y : Fin d → ℝ) {i : Fin d} (hi : k ≤ (i : ℕ)) :
    |retractionScale k ε y * y i| ≤ √(retractedSumSqFrom k ε y) := by
  rw [abs_mul, abs_of_nonneg (retractionScale_nonneg k ε y)]
  have h1 : |y i| ≤ √(sumSqFrom k y) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sq_le_sumSqFrom y (not_lt.2 hi))
  calc retractionScale k ε y * |y i| ≤ retractionScale k ε y * √(sumSqFrom k y) :=
        mul_le_mul_of_nonneg_left h1 (retractionScale_nonneg k ε y)
    _ = √(retractionScale k ε y ^ 2 * sumSqFrom k y) := by
        rw [Real.sqrt_mul' _ (sumSqFrom_nonneg k y), Real.sqrt_sq (retractionScale_nonneg k ε y)]
    _ = √(retractedSumSqFrom k ε y) := by rw [retractionScale_sq_mul_sumSqFrom]

lemma continuous_retractionScale_mul {i : Fin d} (hi : k ≤ (i : ℕ)) :
    Continuous fun y : Fin d → ℝ => retractionScale k ε y * y i := by
  rw [continuous_iff_continuousAt]
  intro y₀
  rcases (sumSqFrom_nonneg k y₀).eq_or_lt with h0 | hpos
  · have hy₀ : y₀ i = 0 := (sumSqFrom_eq_zero_iff k y₀).1 h0.symm i hi
    have hlam : retractedSumSqFrom k ε y₀ = 0 :=
      le_antisymm (h0 ▸ retractedSumSqFrom_le_sumSqFrom k ε y₀) (retractedSumSqFrom_nonneg k ε y₀)
    rw [ContinuousAt, hy₀, mul_zero]
    refine squeeze_zero_norm (fun y => abs_retractionScale_mul_le k ε y hi) ?_
    have := ((continuous_retractedSumSqFrom k ε).sqrt.tendsto y₀)
    rwa [hlam, Real.sqrt_zero] at this
  · exact ((((continuous_retractedSumSqFrom k ε).continuousAt).div (continuous_sumSqFrom k).continuousAt
      hpos.ne').sqrt).mul (continuous_apply i).continuousAt

lemma continuous_handleDeformation :
    Continuous fun p : ℝ × (Fin d → ℝ) => handleDeformation k ε p.1 p.2 := by
  refine continuous_pi fun i => ?_
  by_cases hi : (i : ℕ) < k
  · simp only [handleDeformation, hi, if_true]
    exact (continuous_apply i).comp continuous_snd
  · simp only [handleDeformation, hi, if_false]
    have e : ∀ p : ℝ × (Fin d → ℝ), ((1 - p.1) + p.1 * retractionScale k ε p.2) * p.2 i
        = (1 - p.1) * p.2 i + p.1 * (retractionScale k ε p.2 * p.2 i) := fun p => by ring
    simp_rw [e]
    exact ((continuous_const.sub continuous_fst).mul ((continuous_apply i).comp continuous_snd)).add
      (continuous_fst.mul ((continuous_retractionScale_mul k ε (not_lt.1 hi)).comp continuous_snd))

section

variable {k ε μ}

def handleInclusion (hμ : ∀ r, 0 ≤ μ r) (hμ0 : ε ≤ μ 0) (hmono : Monotone fun r => r + μ r) :
    C(↥(quadraticFormSublevelSet (d := d) k ε ∪ descendingCell k ε), ↥(modifiedSublevelSet (d := d) k ε μ)) where
  toFun x := ⟨(x : Fin d → ℝ), sublevelSet_union_descendingCell_subset_modifiedSublevelSet k ε μ hμ hμ0 hmono x.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val

@[simp] lemma coe_handleInclusion (hμ : ∀ r, 0 ≤ μ r) (hμ0 : ε ≤ μ 0)
    (hmono : Monotone fun r => r + μ r) (x : ↥(quadraticFormSublevelSet (d := d) k ε ∪ descendingCell k ε)) :
    (handleInclusion hμ hμ0 hmono x : Fin d → ℝ) = x := rfl

variable (k ε μ) in
def handleRetraction : C(↥(modifiedSublevelSet (d := d) k ε μ), ↥(quadraticFormSublevelSet (d := d) k ε ∪ descendingCell k ε)) where
  toFun x := ⟨handleDeformation k ε 1 (x : Fin d → ℝ), handleDeformation_one_mem_sublevelSet_union_descendingCell k ε (x : Fin d → ℝ)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_handleDeformation k ε).comp (continuous_const.prodMk continuous_subtype_val)

@[simp] lemma coe_handleRetraction (x : ↥(modifiedSublevelSet (d := d) k ε μ)) :
    (handleRetraction k ε μ x : Fin d → ℝ) = handleDeformation k ε 1 (x : Fin d → ℝ) := rfl

def handleHomotopy (hμ : ∀ r, 0 ≤ μ r) (hμ0 : ε ≤ μ 0) (hanti : Antitone μ)
    (hmono : Monotone fun r => r + μ r) :
    ContinuousMap.Homotopy (ContinuousMap.id ↥(modifiedSublevelSet (d := d) k ε μ))
      ((handleInclusion hμ hμ0 hmono).comp (handleRetraction k ε μ)) where
  toFun p := ⟨handleDeformation k ε (p.1 : ℝ) (p.2 : Fin d → ℝ),
    handleDeformation_mem_modifiedSublevelSet k ε μ hanti p.1.2 p.2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_handleDeformation k ε).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  map_zero_left x := by ext : 1; exact handleDeformation_zero k ε (x : Fin d → ℝ)
  map_one_left x := rfl

@[simp] lemma coe_handleHomotopy_apply (hμ : ∀ r, 0 ≤ μ r) (hμ0 : ε ≤ μ 0) (hanti : Antitone μ)
    (hmono : Monotone fun r => r + μ r) (t : unitInterval) (x : ↥(modifiedSublevelSet (d := d) k ε μ)) :
    (handleHomotopy hμ hμ0 hanti hmono (t, x) : Fin d → ℝ)
      = handleDeformation k ε (t : ℝ) (x : Fin d → ℝ) := rfl

end

lemma antitone_and_monotone_of_deriv (μ : ℝ → ℝ) (hd : Differentiable ℝ μ)
    (hμ' : ∀ r, -1 < deriv μ r ∧ deriv μ r ≤ 0) :
    Antitone μ ∧ Monotone fun r => r + μ r := by
  refine ⟨antitone_of_deriv_nonpos hd fun r => (hμ' r).2, ?_⟩
  have hd' : Differentiable ℝ fun r => r + μ r := differentiable_id.add hd
  refine monotone_of_deriv_nonneg hd' fun r => ?_
  have : deriv (fun r => r + μ r) r = 1 + deriv μ r :=
    ((hasDerivAt_id r).add (hd r).hasDerivAt).deriv
  rw [this]
  linarith [(hμ' r).1]

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

end
