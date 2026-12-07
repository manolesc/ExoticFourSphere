import MonopoleEquations.BubblingCompactness.FactorTopologicalCurrent
open scoped ContDiff Topology
open MeasureTheory Set Filter
noncomputable section
namespace MonopoleEquations
namespace TopologicalCurrentDivergence
variable {r s : ℕ}

theorem factorComponents_contDiffAt (f : GaugeFactor r s) (A : GaugePotential r s) (x : RealFourSpace) (hA : ContDiffAt ℝ 2 A x) (j : Fin 4)
    (m : Fin 3) : ContDiffAt ℝ 2 (factorComponents f A j m) x := by
  cases f with
  | inl a => exact (coordFunctional j (.inl (a, m))).contDiff.contDiffAt.comp x hA
  | inr b =>
    by_cases h : m = 0
    · subst h
      have e : factorComponents (.inr b) A j 0 = (coordFunctional j (.inr b)) ∘ A := by funext y; simp [factorComponents]; rfl
      rw [e]; exact (coordFunctional j (.inr b)).contDiff.contDiffAt.comp x hA
    · simpa [factorComponents, h] using (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : RealFourSpace => (0 : ℝ)) x)

theorem sum_ite_factor_eq (f : GaugeFactor r s) (T : GaugeAlgebraBasisIndex r s → ℝ) :
    (∑ α : GaugeAlgebraBasisIndex r s, if α.factor = f then T α else 0) = match f with
      | .inl a => ∑ m : Fin 3, T (.inl (a, m))
      | .inr b => T (.inr b) := by
  cases f with
  | inl a =>
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, GaugeAlgebraBasisIndex.factor, Sum.map_inl, Sum.map_inr,
      Sum.inl.injEq, reduceCtorEq, if_false, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  | inr b => simp [Fintype.sum_sum_type, GaugeAlgebraBasisIndex.factor]

theorem flatTopologicalChargeDensity_eq_sum_partialDeriv (f : GaugeFactor r s) (A : GaugePotential r s) (x : RealFourSpace) (hA : ContDiffAt ℝ 2 A x) :
    flatTopologicalChargeDensity f A x = 2 * ∑ i, partialDeriv (factorCurrent f A i) i x := by
  have hd : DifferentiableAt ℝ A x := hA.differentiableAt (by norm_num)
  unfold factorCurrent
  rw [sum_partialDeriv_topologicalCurrent_eq _ _ x (factorComponents_contDiffAt f A x hA), flatTopologicalChargeDensity, topologicalChargeDensity_eq, sum_ite_factor_eq]
  cases f with
  | inl a =>
    simp only [fieldStrength_flat_eq A x hd, InfinitesimalGaugeAlgebra.bracket_inl, curvatureComponent, factorComponents, factorCoupling]
    ring
  | inr b =>
    simp [fieldStrength_flat_eq A x hd, InfinitesimalGaugeAlgebra.bracket_inr, curvatureComponent, factorComponents, factorCoupling, Fin.sum_univ_three, partialDeriv]
    ring

theorem factorCurrent_contDiffAt (f : GaugeFactor r s) (A : GaugePotential r s) (x : RealFourSpace) (hA : ContDiffAt ℝ 2 A x) (i : Fin 4) :
    ContDiffAt ℝ 1 (factorCurrent f A i) x := by
  have hu := factorComponents_contDiffAt f A x hA
  have hu1 : ∀ j m, ContDiffAt ℝ 1 (factorComponents f A j m) x := fun j m => (hu j m).of_le (by norm_num)
  have hp : ∀ k l m, ContDiffAt ℝ 1 (fun y => partialDeriv (factorComponents f A l m) k y) x := fun k l m => by
    unfold partialDeriv
    exact ((hu l m).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  unfold factorCurrent topologicalCurrent
  clear hu
  generalize factorComponents f A = u at hu1 hp ⊢
  clear hA
  fun_prop

theorem factorCurrent_congr_of_eventuallyEq (f : GaugeFactor r s) (A A' : GaugePotential r s) (y : RealFourSpace) (h : A =ᶠ[𝓝 y] A') (i : Fin 4) :
    factorCurrent f A i y = factorCurrent f A' i y := by
  have hu : ∀ j m, factorComponents f A j m =ᶠ[𝓝 y] factorComponents f A' j m := fun j m => by
    filter_upwards [h] with z hz
    cases f <;> simp [factorComponents, hz]
  have hu0 : ∀ j m, factorComponents f A j m y = factorComponents f A' j m y := fun j m => (hu j m).eq_of_nhds
  have hp : ∀ k l m, partialDeriv (factorComponents f A l m) k y = partialDeriv (factorComponents f A' l m) k y := fun k l m => by
    unfold partialDeriv; rw [(hu l m).fderiv_eq]
  simp only [factorCurrent, topologicalCurrent, hu0, hp]

end TopologicalCurrentDivergence
end MonopoleEquations
