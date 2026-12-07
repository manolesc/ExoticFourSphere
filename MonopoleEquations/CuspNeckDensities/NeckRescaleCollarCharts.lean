import MonopoleEquations.CuspNeckDensities.RescaledChartDensityBounds
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeckCollarCharts
open MonopoleEquations MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem le_norm_latticeReduce (l a : ℝ) (z : ℂ) (ha : 0 ≤ a) (h1 : a ≤ z.re) (h2 : z.re ≤ l - a) : a ≤ ‖latticeReduce l z‖ := by
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  have e : (latticeReduce l z).re = z.re - (realLatticeIndex l z : ℝ) * l := by simp [latticeReduce, rectangularLatticePoint]
  rw [e]
  rcases le_or_gt (realLatticeIndex l z) 0 with h | h
  · have : (realLatticeIndex l z : ℝ) ≤ 0 := by exact_mod_cast h
    have hl : 0 ≤ l := by linarith
    rw [abs_of_nonneg (by nlinarith)]; nlinarith
  · have : (1 : ℝ) ≤ realLatticeIndex l z := by exact_mod_cast h
    have hl : 0 ≤ l := by linarith
    rw [abs_of_nonpos (by nlinarith)]; nlinarith

section
variable [hN : Fact NeckRescalingFamilyProperties] [hM : Fact NeckRescaleProperties] {G Gi : ℝ → ℝ} (hG : IsNeckCoordinate G Gi)
include hG

theorem periodicNeckRescale_eq_neckRescale {A A' s : ℝ} (hA : 0 < A) (hA' : 0 < A') (h0 : 0 < s) (h1 : s < A) :
    periodicNeckRescale G Gi A A' s = neckRescale G Gi A A' s := by
  have h := ((hN.out G Gi hG).2.2.2.2 A A' hA hA').2.1 s
  have hm : 0 ≤ min A A' / 4 := by positivity
  have e := h.2.2.2.2.2.2.2.2.2.1 (by linarith) (by linarith)
  rw [e]
  unfold lineNeckRescale; rw [if_neg (by linarith), if_neg (by linarith)]

theorem neckRescale_eq_self_of_le_quarter {A A' x : ℝ} (hA : 0 < A) (hA' : 0 < A') (h0 : 0 < x) (h1 : x ≤ A / 4) (h2 : x ≤ A' / 4) :
    neckRescale G Gi A A' x = x :=
  ((hM.out G Gi hG).1 A A' x hA hA' ⟨h0, by linarith⟩).2.2.2.2.1 h1 h2
theorem neckRescale_sub_eq_sub {A A' x : ℝ} (hA : 0 < A) (hA' : 0 < A') (h0 : 0 < x) (h1 : x < A) :
    neckRescale G Gi A A' (A - x) = A' - neckRescale G Gi A A' x :=
  ((hM.out G Gi hG).1 A A' x hA hA' ⟨h0, h1⟩).2.2.1
theorem neckRescale_self_self {A x : ℝ} (hA : 0 < A) (h0 : 0 < x) (h1 : x < A) : neckRescale G Gi A A x = x :=
  ((hM.out G Gi hG).1 A A x hA hA ⟨h0, h1⟩).2.1

theorem neckRescale_mem_margin {A A' a x : ℝ} (hA : 0 < A) (hA' : 0 < A') (ha : 0 < a) (haA : a ≤ A / 4) (haA' : a ≤ A' / 4)
    (h1 : a ≤ x) (h2 : x ≤ A - a) : a ≤ neckRescale G Gi A A' x ∧ neckRescale G Gi A A' x ≤ A' - a := by
  have m := (strictMonoOn_neckRescale hG hA hA').monotoneOn
  have fa := neckRescale_eq_self_of_le_quarter hG hA hA' ha haA haA'
  have s := neckRescale_sub_eq_sub hG hA hA' ha (by linarith)
  constructor
  · have := m (a := a) (b := x) ⟨ha, by linarith⟩ ⟨by linarith, by linarith⟩ h1
    linarith
  · have := m (a := x) (b := A - a) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h2
    linarith
end

theorem modulusChange_eq_neckRescale [Fact NeckRescalingFamilyProperties] [Fact NeckRescaleProperties] (P : LengthIndependentData) (hP : P.StandardHypotheses) {l₁ l₂ : ℝ} (h1 : 10 < l₁) (h2 : 10 < l₂)
    (z : ℂ) (hz1 : 1 ≤ z.re) (hz2 : z.re ≤ l₁ - 1) :
    P.modulusChange l₁ l₂ z = neckRescale P.profile P.profileInv l₁ l₂ z.re + z.im * I := by
  rw [(hP.modulusChangeSpec.eq_stripNeckRescale_of_far l₁ l₂ h1 h2 z (le_trans (by norm_num) (le_norm_latticeReduce l₁ 1 z zero_le_one hz1 hz2))).1, stripNeckRescale,
    periodicNeckRescale_eq_neckRescale hP.isAdmissible.isNeckCoordinate (by linarith) (by linarith) (by linarith) (by linarith)]

end MonopoleEquations.NeckCollarCharts
