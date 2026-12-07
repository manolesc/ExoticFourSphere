import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations.PlanarIteratedPartialDerivSum

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

def partialDeriv (b : Bool) (g : ℂ → A) : ℂ → A := fun z => fderiv ℝ g z (if b then Complex.I else 1)

noncomputable def iteratedPartialDeriv : List Bool → (ℂ → A) → (ℂ → A)
  | [], g => g
  | b :: τ, g => iteratedPartialDeriv τ (partialDeriv b g)

theorem iteratedPartialDeriv_append (τ : List Bool) (b : Bool) (g : ℂ → A) : iteratedPartialDeriv (τ ++ [b]) g = partialDeriv b (iteratedPartialDeriv τ g) := by
  induction τ generalizing g with
  | nil => rfl
  | cons c τ ih => exact ih (partialDeriv c g)

theorem top_add_one_le_top : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
  rw [← WithTop.coe_one, ← WithTop.coe_add]; exact WithTop.coe_le_coe.2 le_top

theorem contDiff_partialDeriv (b : Bool) {g : ℂ → A} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (partialDeriv b g) :=
  (hg.fderiv_right top_add_one_le_top).clm_apply contDiff_const

theorem hasCompactSupport_partialDeriv (b : Bool) {g : ℂ → A} (hg : HasCompactSupport g) : HasCompactSupport (partialDeriv b g) :=
  HasCompactSupport.fderiv_apply ℝ hg _

theorem contDiff_iteratedPartialDeriv (τ : List Bool) {g : ℂ → A} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (iteratedPartialDeriv τ g) := by
  induction τ generalizing g with
  | nil => exact hg
  | cons c τ ih => exact ih (contDiff_partialDeriv c hg)

theorem hasCompactSupport_iteratedPartialDeriv (τ : List Bool) {g : ℂ → A} (hg : HasCompactSupport g) : HasCompactSupport (iteratedPartialDeriv τ g) := by
  induction τ generalizing g with
  | nil => exact hg
  | cons c τ ih => exact ih (hasCompactSupport_partialDeriv c hg)

theorem norm_ite_I_one (b : Bool) : ‖(if b then Complex.I else (1 : ℂ))‖ = 1 := by
  cases b <;> simp

theorem norm_iteratedFDeriv_partialDeriv_le (b : Bool) {g : ℂ → A} (hg : ContDiff ℝ ∞ g) (n : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ n (partialDeriv b g) z‖ ≤ ‖iteratedFDeriv ℝ (n + 1) g z‖ := by
  set v : ℂ := if b then Complex.I else 1
  set L : (ℂ →L[ℝ] A) →L[ℝ] A := ContinuousLinearMap.apply ℝ A v
  have e : partialDeriv b g = L ∘ fderiv ℝ g := rfl
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
    have hv : ‖v‖ = 1 := norm_ite_I_one b
    calc ‖L T‖ = ‖T v‖ := rfl
      _ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
      _ = 1 * ‖T‖ := by rw [hv]; ring
  have hd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right top_add_one_le_top
  rw [e, L.iteratedFDeriv_comp_left hd.contDiffAt (WithTop.coe_le_coe.2 le_top),
    ← norm_iteratedFDeriv_fderiv]
  refine (L.norm_compContinuousMultilinearMap_le _).trans ?_
  calc ‖L‖ * ‖iteratedFDeriv ℝ n (fderiv ℝ g) z‖ ≤ 1 * ‖iteratedFDeriv ℝ n (fderiv ℝ g) z‖ := by
        gcongr
    _ = _ := one_mul _

theorem norm_iteratedFDeriv_succ_le_partialDeriv {g : ℂ → A} (hg : ContDiff ℝ ∞ g) (n : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ (n + 1) g z‖ ≤
      ‖iteratedFDeriv ℝ n (partialDeriv false g) z‖ + ‖iteratedFDeriv ℝ n (partialDeriv true g) z‖ := by
  set P : A →L[ℝ] ℂ →L[ℝ] A := ContinuousLinearMap.smulRightL ℝ ℂ A Complex.reCLM
  set Q : A →L[ℝ] ℂ →L[ℝ] A := ContinuousLinearMap.smulRightL ℝ ℂ A Complex.imCLM
  have hP : ‖P‖ ≤ 1 := by
    refine ((ContinuousLinearMap.smulRightL ℝ ℂ A).le_opNorm Complex.reCLM).trans ?_
    rw [Complex.reCLM_norm, mul_one]; exact ContinuousLinearMap.norm_smulRightL_le
  have hQ : ‖Q‖ ≤ 1 := by
    refine ((ContinuousLinearMap.smulRightL ℝ ℂ A).le_opNorm Complex.imCLM).trans ?_
    rw [Complex.imCLM_norm, mul_one]; exact ContinuousLinearMap.norm_smulRightL_le
  have e : fderiv ℝ g = (P ∘ partialDeriv false g) + (Q ∘ partialDeriv true g) := by
    funext y
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [Pi.add_apply, Function.comp_apply, P, Q, partialDeriv, ContinuousLinearMap.smulRightL,
      Bool.false_eq_true, if_false, if_true]
    simp
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have h1 : ContDiff ℝ ∞ (partialDeriv false g) := contDiff_partialDeriv false hg
  have h2 : ContDiff ℝ ∞ (partialDeriv true g) := contDiff_partialDeriv true hg
  have hP1 : ContDiff ℝ ∞ (P ∘ partialDeriv false g) := P.contDiff.comp h1
  have hQ1 : ContDiff ℝ ∞ (Q ∘ partialDeriv true g) := Q.contDiff.comp h2
  rw [← norm_iteratedFDeriv_fderiv, e, iteratedFDeriv_add_apply
    (hP1.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) (hQ1.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
    P.iteratedFDeriv_comp_left h1.contDiffAt (WithTop.coe_le_coe.2 le_top),
    Q.iteratedFDeriv_comp_left h2.contDiffAt (WithTop.coe_le_coe.2 le_top)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (P.norm_compContinuousMultilinearMap_le _).trans ?_
    calc ‖P‖ * _ ≤ 1 * ‖iteratedFDeriv ℝ n (partialDeriv false g) z‖ := by gcongr
      _ = _ := one_mul _
  · refine (Q.norm_compContinuousMultilinearMap_le _).trans ?_
    calc ‖Q‖ * _ ≤ 1 * ‖iteratedFDeriv ℝ n (partialDeriv true g) z‖ := by gcongr
      _ = _ := one_mul _

end

end MonopoleEquations.PlanarIteratedPartialDerivSum
