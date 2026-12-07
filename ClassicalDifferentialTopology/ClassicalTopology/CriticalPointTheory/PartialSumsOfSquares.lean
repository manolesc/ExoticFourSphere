import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations

open scoped Topology
open Set Function

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

variable {d : ℕ}

def sumSqBelow (k : ℕ) (y : Fin d → ℝ) : ℝ := ∑ i : Fin d, if (i : ℕ) < k then y i ^ 2 else 0

def sumSqFrom (k : ℕ) (y : Fin d → ℝ) : ℝ := ∑ i : Fin d, if (i : ℕ) < k then 0 else y i ^ 2

def weightedSumSq (w y : Fin d → ℝ) : ℝ := ∑ i : Fin d, w i * y i ^ 2

lemma sumSqBelow_nonneg (k : ℕ) (y : Fin d → ℝ) : 0 ≤ sumSqBelow k y :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

lemma sumSqFrom_nonneg (k : ℕ) (y : Fin d → ℝ) : 0 ≤ sumSqFrom k y :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

@[simp] lemma sumSqBelow_zero (k : ℕ) : sumSqBelow k (0 : Fin d → ℝ) = 0 := by simp [sumSqBelow]

@[simp] lemma sumSqFrom_zero (k : ℕ) : sumSqFrom k (0 : Fin d → ℝ) = 0 := by simp [sumSqFrom]

lemma sumSqBelow_apply_eq_weightedSumSq (k : ℕ) (y : Fin d → ℝ) :
    sumSqBelow k y = weightedSumSq (fun i => if (i : ℕ) < k then 1 else 0) y := by
  unfold sumSqBelow weightedSumSq
  exact Finset.sum_congr rfl fun i _ => by by_cases h : (i : ℕ) < k <;> simp [h]

lemma sumSqFrom_apply_eq_weightedSumSq (k : ℕ) (y : Fin d → ℝ) :
    sumSqFrom k y = weightedSumSq (fun i => if (i : ℕ) < k then 0 else 1) y := by
  unfold sumSqFrom weightedSumSq
  exact Finset.sum_congr rfl fun i _ => by by_cases h : (i : ℕ) < k <;> simp [h]

lemma sumSqBelow_eq_weightedSumSq (k : ℕ) : sumSqBelow (d := d) k = weightedSumSq (fun i => if (i : ℕ) < k then 1 else 0) :=
  funext (sumSqBelow_apply_eq_weightedSumSq k)

lemma sumSqFrom_eq_weightedSumSq (k : ℕ) : sumSqFrom (d := d) k = weightedSumSq (fun i => if (i : ℕ) < k then 0 else 1) :=
  funext (sumSqFrom_apply_eq_weightedSumSq k)

lemma sumSqBelow_add_sumSqFrom (k : ℕ) (y : Fin d → ℝ) : sumSqBelow k y + sumSqFrom k y = ∑ i, y i ^ 2 := by
  rw [sumSqBelow, sumSqFrom, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

lemma sumSqBelow_le_sum_sq (k : ℕ) (y : Fin d → ℝ) : sumSqBelow k y ≤ ∑ i, y i ^ 2 := by
  rw [← sumSqBelow_add_sumSqFrom k y]; exact le_add_of_nonneg_right (sumSqFrom_nonneg k y)

lemma sumSqFrom_le_sum_sq (k : ℕ) (y : Fin d → ℝ) : sumSqFrom k y ≤ ∑ i, y i ^ 2 := by
  rw [← sumSqBelow_add_sumSqFrom k y]; exact le_add_of_nonneg_left (sumSqBelow_nonneg k y)

lemma sq_le_sumSqBelow {k : ℕ} (y : Fin d → ℝ) {i : Fin d} (hi : (i : ℕ) < k) : y i ^ 2 ≤ sumSqBelow k y := by
  refine (Finset.single_le_sum (fun j _ => ?_) (Finset.mem_univ i)).trans_eq' (by simp [hi])
  split_ifs <;> positivity

lemma sq_le_sumSqFrom {k : ℕ} (y : Fin d → ℝ) {i : Fin d} (hi : ¬ (i : ℕ) < k) :
    y i ^ 2 ≤ sumSqFrom k y := by
  refine (Finset.single_le_sum (fun j _ => ?_) (Finset.mem_univ i)).trans_eq' (by simp [hi])
  split_ifs <;> positivity

lemma continuous_weightedSumSq (w : Fin d → ℝ) : Continuous (weightedSumSq w) := by unfold weightedSumSq; fun_prop

lemma continuous_sumSqBelow (k : ℕ) : Continuous (sumSqBelow (d := d) k) := by
  rw [sumSqBelow_eq_weightedSumSq]; exact continuous_weightedSumSq _

lemma continuous_sumSqFrom (k : ℕ) : Continuous (sumSqFrom (d := d) k) := by
  rw [sumSqFrom_eq_weightedSumSq]; exact continuous_weightedSumSq _

lemma contDiff_weightedSumSq (w : Fin d → ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (weightedSumSq w) := by
  unfold weightedSumSq; fun_prop

lemma contDiff_sumSqBelow (k : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (sumSqBelow (d := d) k) := by
  rw [sumSqBelow_eq_weightedSumSq]; exact contDiff_weightedSumSq _

lemma contDiff_sumSqFrom (k : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (sumSqFrom (d := d) k) := by
  rw [sumSqFrom_eq_weightedSumSq]; exact contDiff_weightedSumSq _

def weightedSumSqDeriv (w y : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin d, (2 * w i * y i) • (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)

@[simp] lemma weightedSumSqDeriv_apply (w y v : Fin d → ℝ) : weightedSumSqDeriv w y v = ∑ i, 2 * w i * y i * v i := by
  simp [weightedSumSqDeriv, ContinuousLinearMap.sum_apply]

@[simp] lemma weightedSumSqDeriv_zero (w : Fin d → ℝ) : weightedSumSqDeriv w 0 = 0 := by
  simp [weightedSumSqDeriv]

lemma weightedSumSqDeriv_apply_single (w y : Fin d → ℝ) (j : Fin d) :
    weightedSumSqDeriv w y (Pi.single j 1) = 2 * w j * y j := by
  rw [weightedSumSqDeriv_apply]
  simp [Pi.single_apply, Finset.sum_ite_eq']

lemma hasFDerivAt_weightedSumSq (w y : Fin d → ℝ) : HasFDerivAt (weightedSumSq w) (weightedSumSqDeriv w y) y := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin d)), HasFDerivAt (fun y : Fin d → ℝ => w i * y i ^ 2)
      ((2 * w i * y i) • (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)) y := by
    intro i _
    have hp := (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := y)
    have hmul := (hp.mul hp).const_mul (w i)
    simp only [Pi.mul_apply, ContinuousLinearMap.proj_apply, ← sq] at hmul
    refine hmul.congr_fderiv ?_
    ext v; simp [ContinuousLinearMap.smul_apply] <;> ring
  unfold weightedSumSq weightedSumSqDeriv
  exact HasFDerivAt.fun_sum h

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory
