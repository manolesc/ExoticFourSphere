import MonopoleEquations.CuspNeckDensities.TwoLogCosecantProfileChainRule
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.PeriodicCosecantProfile
open MonopoleEquations.SurfaceDegenerationHypotheses

variable {sm : ℝ → ℝ}

def nearMultipleWindow (j : ℤ) : Set (ℝ × ℝ) := {q | 4 < q.1 ∧ |q.2 - j * q.1| < q.1 / 2}

def betweenMultiplesWindow (j : ℤ) : Set (ℝ × ℝ) := {q | 4 < q.1 ∧ 1 < q.2 - j * q.1 ∧ q.2 - j * q.1 < q.1 - 1}

lemma isOpen_nearMultipleWindow (j : ℤ) : IsOpen (nearMultipleWindow j) :=
  (isOpen_lt continuous_const continuous_fst).and (isOpen_lt (by fun_prop) (by fun_prop))

lemma isOpen_betweenMultiplesWindow (j : ℤ) : IsOpen (betweenMultiplesWindow j) :=
  (isOpen_lt continuous_const continuous_fst).and
    ((isOpen_lt continuous_const (by fun_prop)).and (isOpen_lt (by fun_prop) (by fun_prop)))

lemma contDiffOn_twoLogCosecantProfile_nearMultipleWindow (hsm : IsSmoothAbs sm) (L : TwoLogCosecantProfileProperties) {s : ℝ} (hs : 1 ≤ s) (j : ℤ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => twoLogCosecantProfile (q.1 + 2 * s)⁻¹ (sm (q.2 - j * q.1) + s)) (nearMultipleWindow j) := by
  have hφ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => ((q.1 + 2 * s)⁻¹, sm (q.2 - j * q.1) + s)) (nearMultipleWindow j) := by
    refine ContDiffOn.prodMk ?_ ?_
    · exact (contDiff_fst.add contDiff_const).contDiffOn.inv (fun q hq => by
        have : 4 < q.1 := hq.1
        exact ne_of_gt (by linarith))
    · exact ((hsm.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 - j * q.1)).add
        contDiff_const).contDiffOn
  refine L.contDiffOn.comp hφ ?_
  intro q hq
  obtain ⟨h4, hy⟩ := hq
  have b := hsm.abs_bounds_and_deriv_bounds (q.2 - j * q.1)
  have hy0 := abs_nonneg (q.2 - j * q.1)
  have hA : 0 < q.1 + 2 * s := by linarith
  have ha : 0 < sm (q.2 - j * q.1) + s := by linarith [b.1]
  show 0 < sm (q.2 - j * q.1) + s ∧ |(q.1 + 2 * s)⁻¹ * (sm (q.2 - j * q.1) + s)| < 1
  refine ⟨ha, ?_⟩
  rw [abs_of_pos (mul_pos (inv_pos.2 hA) ha), inv_mul_lt_iff₀ hA]
  linarith [b.2.1]

lemma contDiffOn_twoLogCosecantProfile_betweenMultiplesWindow (L : TwoLogCosecantProfileProperties) {s : ℝ} (hs : 1 ≤ s) (j : ℤ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => twoLogCosecantProfile (q.1 + 2 * s)⁻¹ (q.2 - j * q.1 + s)) (betweenMultiplesWindow j) := by
  have hφ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => ((q.1 + 2 * s)⁻¹, q.2 - j * q.1 + s)) (betweenMultiplesWindow j) := by
    refine ContDiffOn.prodMk ?_ ?_
    · exact (contDiff_fst.add contDiff_const).contDiffOn.inv (fun q hq => by
        have : 4 < q.1 := hq.1
        exact ne_of_gt (by linarith))
    · exact (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 - j * q.1 + s).contDiffOn
  refine L.contDiffOn.comp hφ ?_
  intro q hq
  obtain ⟨h4, h1, h2⟩ := hq
  have hA : 0 < q.1 + 2 * s := by linarith
  have ha : 0 < q.2 - j * q.1 + s := by linarith
  show 0 < q.2 - j * q.1 + s ∧ |(q.1 + 2 * s)⁻¹ * (q.2 - j * q.1 + s)| < 1
  refine ⟨ha, ?_⟩
  rw [abs_of_pos (mul_pos (inv_pos.2 hA) ha), inv_mul_lt_iff₀ hA]
  linarith

lemma contDiffOn_periodicCosecantProfile (hsm : IsSmoothAbs sm) (L : TwoLogCosecantProfileProperties) {s : ℝ} (hs : 1 ≤ s) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => periodicCosecantProfile sm s q.1 q.2) {q | 4 < q.1} := by
  apply contDiffOn_of_locally_contDiffOn
  intro q hq
  have hq' : 4 < q.1 := hq
  obtain ⟨j, hj | hj⟩ := exists_int_abs_sub_lt_or_mem_Ioo hq' q.2
  · refine ⟨nearMultipleWindow j, isOpen_nearMultipleWindow j, ⟨hq', hj⟩, ?_⟩
    refine ((contDiffOn_twoLogCosecantProfile_nearMultipleWindow hsm L hs j).mono inter_subset_right).congr (fun p hp => ?_)
    have h4 : 4 < p.1 := hp.2.1
    exact periodicCosecantProfile_eq_of_abs_sub_le hsm (by linarith) j hp.2.2.le
  · refine ⟨betweenMultiplesWindow j, isOpen_betweenMultiplesWindow j, ⟨hq', hj⟩, ?_⟩
    refine ((contDiffOn_twoLogCosecantProfile_betweenMultiplesWindow L hs j).mono inter_subset_right).congr (fun p hp => ?_)
    have h4 : 4 < p.1 := hp.2.1
    exact periodicCosecantProfile_eq_of_sub_int_mul_mem_Icc hsm L (by linarith) h4 j hp.2.2.1.le hp.2.2.2.le

end MonopoleEquations.PeriodicCosecantProfile
