import MonopoleEquations.BubblingCompactness.AlternatingSymbolSums
open scoped ContDiff
noncomputable section
namespace MonopoleEquations
namespace TopologicalCurrentDivergence

abbrev FourSpace := EuclideanSpace ℝ (Fin 4)

def partialDeriv (g : FourSpace → ℝ) (k : Fin 4) (y : FourSpace) : ℝ := fderiv ℝ g y (EuclideanSpace.single k 1)

def topologicalCurrent (c : ℝ) (u : Fin 4 → Fin 3 → FourSpace → ℝ) (i : Fin 4) (y : FourSpace) : ℝ :=
  ∑ j, ∑ k, ∑ l, alternatingSymbolFour i j k l * (∑ m, u j m y * partialDeriv (u l m) k y +
    c / 3 * ∑ m, ∑ p, ∑ q, alternatingSymbolThree m p q * (u j m y * (u k p y * u l q y)))

def curvatureComponent (c : ℝ) (u : Fin 4 → Fin 3 → FourSpace → ℝ) (x : FourSpace) (i j : Fin 4) (m : Fin 3) : ℝ :=
  partialDeriv (u j m) i x - partialDeriv (u i m) j x + c * crossProduct (fun p => u i p x) (fun p => u j p x) m

theorem sum_partialDeriv_topologicalCurrent_eq (c : ℝ) (u : Fin 4 → Fin 3 → FourSpace → ℝ) (x : FourSpace)
    (hu : ∀ j m, ContDiffAt ℝ 2 (u j m) x) :
    ∑ i, partialDeriv (topologicalCurrent c u i) i x = 2 * ∑ m, (curvatureComponent c u x 0 1 m * curvatureComponent c u x 2 3 m +
      curvatureComponent c u x 0 2 m * curvatureComponent c u x 3 1 m + curvatureComponent c u x 0 3 m * curvatureComponent c u x 1 2 m) := by
  have hU : ∀ j m, HasFDerivAt (u j m) (fderiv ℝ (u j m) x) x := fun j m =>
    ((hu j m).differentiableAt (by norm_num)).hasFDerivAt
  have hP : ∀ k l m, HasFDerivAt (fun y => partialDeriv (u l m) k y)
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))) ∘L
        fderiv ℝ (fderiv ℝ (u l m)) x) x := fun k l m =>
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).hasFDerivAt.comp x
      (((hu l m).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hsym : ∀ i k l m, fderiv ℝ (fderiv ℝ (u l m)) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single k 1) = fderiv ℝ (fderiv ℝ (u l m)) x (EuclideanSpace.single k 1)
      (EuclideanSpace.single i 1) := fun i k l m =>
    (hu l m).isSymmSndFDerivAt (by simp) _ _
  have hK : ∀ i, HasFDerivAt (topologicalCurrent c u i) (∑ j, ∑ k, ∑ l, alternatingSymbolFour i j k l •
      ((∑ m, (u j m x • ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))) ∘L
        fderiv ℝ (fderiv ℝ (u l m)) x) + partialDeriv (u l m) k x • fderiv ℝ (u j m) x)) +
       (c / 3) • ∑ m, ∑ p, ∑ q, alternatingSymbolThree m p q • (u j m x • (u k p x • fderiv ℝ (u l q) x +
         u l q x • fderiv ℝ (u k p) x) + (u k p x * u l q x) • fderiv ℝ (u j m) x))) x := by
    intro i
    unfold topologicalCurrent
    exact HasFDerivAt.fun_sum fun j _ => HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun l _ =>
      (((HasFDerivAt.fun_sum fun m _ => (hU j m).fun_mul (hP k l m)).fun_add
        ((HasFDerivAt.fun_sum fun m _ => HasFDerivAt.fun_sum fun p _ => HasFDerivAt.fun_sum fun q _ =>
          ((hU j m).fun_mul ((hU k p).fun_mul (hU l q))).const_mul (alternatingSymbolThree m p q)).const_mul (c / 3))).const_mul
        (alternatingSymbolFour i j k l))
  have hD : ∀ i, partialDeriv (topologicalCurrent c u i) i x = ∑ j, ∑ k, ∑ l, alternatingSymbolFour i j k l *
      (∑ m, (u j m x * fderiv ℝ (fderiv ℝ (u l m)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single k 1) + partialDeriv (u l m) k x * partialDeriv (u j m) i x) +
       c / 3 * ∑ m, ∑ p, ∑ q, alternatingSymbolThree m p q * (u j m x * (u k p x * partialDeriv (u l q) i x +
         u l q x * partialDeriv (u k p) i x) + (u k p x * u l q x) * partialDeriv (u j m) i x)) := by
    intro i
    unfold partialDeriv
    rw [(hK i).fderiv]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply]
    rfl
  simp only [hD]
  unfold curvatureComponent
  exact sum_alternatingSymbolFour_currentTerms_eq_of_summands c (fun j m => u j m x) (fun i j m => partialDeriv (u j m) i x)
    (fun i k l m => fderiv ℝ (fderiv ℝ (u l m)) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single k 1)) (fun i k l m => hsym i k l m) _ _
    (fun i j k l m => by ring) (fun i j k l m p q => by ring)

end TopologicalCurrentDivergence
end MonopoleEquations
