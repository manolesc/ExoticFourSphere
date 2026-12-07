import MonopoleEquations.CuspNeckDensities.PeriodicNeckRescaleSmoothness
open scoped ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses.NeckRescale
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.PeriodicNeckRescale

theorem neckRescale_trans [Fact NeckRescaleProperties] (G Gi : ℝ → ℝ) (hG : IsNeckCoordinate G Gi) (A A' : ℝ) (hA : 0 < A) (hA' : 0 < A') :
    ∀ A'', 0 < A'' → ∀ x, lineNeckRescale G Gi A' A'' (lineNeckRescale G Gi A A' x) = lineNeckRescale G Gi A A'' x ∧
      periodicNeckRescale G Gi A' A'' (periodicNeckRescale G Gi A A' x) = periodicNeckRescale G Gi A A'' x :=
  fun _ hA'' _ => ⟨lineNeckRescale_comp hG hA hA' hA'', periodicNeckRescale_comp hG hA hA' hA''⟩

theorem neckRescale_spec [Fact NeckRescaleProperties] (G Gi : ℝ → ℝ) (hG : IsNeckCoordinate G Gi) (A A' : ℝ) (hA : 0 < A) (hA' : 0 < A') :
    ∀ x, lineNeckRescale G Gi A A x = x ∧ periodicNeckRescale G Gi A A x = x ∧ 0 < deriv (lineNeckRescale G Gi A A') x ∧
      0 < deriv (periodicNeckRescale G Gi A A') x ∧ lineNeckRescale G Gi A A' (A - x) = A' - lineNeckRescale G Gi A A' x ∧
      periodicNeckRescale G Gi A A' (-x) = -periodicNeckRescale G Gi A A' x ∧ (∀ j : ℤ, periodicNeckRescale G Gi A A' (x + j * A) = periodicNeckRescale G Gi A A' x + j * A') ∧
      (x ≤ min A A' / 4 → lineNeckRescale G Gi A A' x = x) ∧ (A - min A A' / 4 ≤ x → lineNeckRescale G Gi A A' x = x - A + A') ∧
      (-(min A A' / 4) ≤ x → x ≤ A + min A A' / 4 → periodicNeckRescale G Gi A A' x = lineNeckRescale G Gi A A' x) ∧
      (A' ≤ A → 0 ≤ x → x ≤ A → |lineNeckRescale G Gi A A' x / A' - 1 / 2| ≤ |x / A - 1 / 2|) := fun x =>
  ⟨lineNeckRescale_self hG hA, periodicNeckRescale_self hG hA, deriv_lineNeckRescale_pos hG hA hA' x, deriv_periodicNeckRescale_pos hG hA hA' x, lineNeckRescale_sub_left hG hA hA',
    periodicNeckRescale_neg hG hA hA', fun j => periodicNeckRescale_add_intCast_mul hA j, lineNeckRescale_of_le_min_div_four hG hA hA', lineNeckRescale_of_sub_min_div_four_le hG hA hA', periodicNeckRescale_eq_lineNeckRescale hG hA hA',
    fun hle h0 h1 => abs_lineNeckRescale_sub_self_le hG hA hA' hle h0 h1⟩

theorem isSmoothDiffeomorphFamily_lineNeckRescale [Fact NeckRescaleProperties] (G Gi : ℝ → ℝ) (hG : IsNeckCoordinate G Gi) :
    IsSmoothDiffeomorphFamily positiveQuadrant (fun p => lineNeckRescale G Gi p.1 p.2) (fun p => lineNeckRescale G Gi p.2 p.1) := lineNeckRescale_isSmoothDiffeomorphFamily hG

theorem isSmoothDiffeomorphFamily_periodicNeckRescale [Fact NeckRescaleProperties] (G Gi : ℝ → ℝ) (hG : IsNeckCoordinate G Gi) :
    IsSmoothDiffeomorphFamily positiveQuadrant (fun p => periodicNeckRescale G Gi p.1 p.2) (fun p => periodicNeckRescale G Gi p.2 p.1) := periodicNeckRescale_isSmoothDiffeomorphFamily hG

end MonopoleEquations.SurfaceDegenerationHypotheses.NeckRescale
