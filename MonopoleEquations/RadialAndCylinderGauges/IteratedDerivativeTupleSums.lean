import MonopoleEquations.RadialAndCylinderGauges.PlanarPartialDerivatives
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations.PlanarIteratedPartialDerivSum

noncomputable def sumBoolTuples : ℕ → (List Bool → ℝ) → ℝ
  | 0, F => F []
  | n + 1, F => sumBoolTuples n (fun τ => F (false :: τ)) + sumBoolTuples n (fun τ => F (true :: τ))

theorem sumBoolTuples_succ : ∀ (n : ℕ) (F : List Bool → ℝ),
    sumBoolTuples (n + 1) F = sumBoolTuples n (fun τ => F (τ ++ [false]) + F (τ ++ [true]))
  | 0, _ => rfl
  | n + 1, F => by
    show sumBoolTuples (n + 1) (fun τ => F (false :: τ)) + sumBoolTuples (n + 1) (fun τ => F (true :: τ)) = _
    rw [sumBoolTuples_succ n, sumBoolTuples_succ n]; rfl

theorem sumBoolTuples_mono : ∀ (n : ℕ) (F G : List Bool → ℝ), (∀ τ, τ.length = n → F τ ≤ G τ) → sumBoolTuples n F ≤ sumBoolTuples n G
  | 0, _, _, h => h [] rfl
  | n + 1, _, _, h => add_le_add (sumBoolTuples_mono n _ _ fun τ hτ => h _ (by simp [hτ]))
      (sumBoolTuples_mono n _ _ fun τ hτ => h _ (by simp [hτ]))

theorem sumBoolTuples_add : ∀ (n : ℕ) (F G : List Bool → ℝ), sumBoolTuples n (fun τ => F τ + G τ) = sumBoolTuples n F + sumBoolTuples n G
  | 0, _, _ => rfl
  | n + 1, F, G => by
    simp only [sumBoolTuples]; rw [sumBoolTuples_add n, sumBoolTuples_add n]; ring

theorem sumBoolTuples_const_mul : ∀ (n : ℕ) (c : ℝ) (F : List Bool → ℝ), sumBoolTuples n (fun τ => c * F τ) = c * sumBoolTuples n F
  | 0, _, _ => rfl
  | n + 1, c, F => by
    simp only [sumBoolTuples]; rw [sumBoolTuples_const_mul n, sumBoolTuples_const_mul n]; ring

theorem sumBoolTuples_const : ∀ (n : ℕ) (c : ℝ), sumBoolTuples n (fun _ => c) = 2 ^ n * c
  | 0, _ => by simp [sumBoolTuples]
  | n + 1, c => by
    simp only [sumBoolTuples]; rw [sumBoolTuples_const n]; ring

theorem sumBoolTuples_nonneg (n : ℕ) (F : List Bool → ℝ) (h : ∀ τ, 0 ≤ F τ) : 0 ≤ sumBoolTuples n F := by
  have := sumBoolTuples_mono n (fun _ => 0) F (fun τ _ => h τ)
  rwa [sumBoolTuples_const, mul_zero] at this

theorem sq_sumBoolTuples_le : ∀ (n : ℕ) (F : List Bool → ℝ), sumBoolTuples n F ^ 2 ≤ 2 ^ n * sumBoolTuples n (fun τ => F τ ^ 2)
  | 0, _ => by simp [sumBoolTuples]
  | n + 1, F => by
    simp only [sumBoolTuples]
    have h1 := sq_sumBoolTuples_le n (fun τ => F (false :: τ))
    have h2 := sq_sumBoolTuples_le n (fun τ => F (true :: τ))
    set a := sumBoolTuples n (fun τ => F (false :: τ))
    set b := sumBoolTuples n (fun τ => F (true :: τ))
    rw [pow_succ 2 n]
    nlinarith [sq_nonneg (a - b), pow_pos (two_pos : (0:ℝ) < 2) n]

theorem integrable_and_integral_sumBoolTuples : ∀ (n : ℕ) (F : List Bool → ℂ → ℝ), (∀ τ, Integrable (F τ)) →
    Integrable (fun z => sumBoolTuples n (fun τ => F τ z)) ∧ ∫ z, sumBoolTuples n (fun τ => F τ z) = sumBoolTuples n (fun τ => ∫ z, F τ z)
  | 0, _, h => ⟨h [], rfl⟩
  | n + 1, F, h => by
    obtain ⟨i1, e1⟩ := integrable_and_integral_sumBoolTuples n (fun τ => F (false :: τ)) (fun τ => h _)
    obtain ⟨i2, e2⟩ := integrable_and_integral_sumBoolTuples n (fun τ => F (true :: τ)) (fun τ => h _)
    refine ⟨i1.add i2, ?_⟩
    simp only [sumBoolTuples]
    rw [integral_add i1 i2, e1, e2]

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem norm_iteratedFDeriv_le_sumBoolTuples : ∀ (n : ℕ) (g : ℂ → A), ContDiff ℝ ∞ g → ∀ z,
    ‖iteratedFDeriv ℝ n g z‖ ≤ sumBoolTuples n (fun τ => ‖iteratedPartialDeriv τ g z‖)
  | 0, g, _, z => by rw [norm_iteratedFDeriv_zero]; rfl
  | n + 1, g, hg, z => (norm_iteratedFDeriv_succ_le_partialDeriv hg n z).trans (add_le_add
      (norm_iteratedFDeriv_le_sumBoolTuples n _ (contDiff_partialDeriv false hg) z) (norm_iteratedFDeriv_le_sumBoolTuples n _ (contDiff_partialDeriv true hg) z))

theorem norm_iteratedPartialDeriv_le_norm_iteratedFDeriv : ∀ (τ : List Bool) (g : ℂ → A), ContDiff ℝ ∞ g → ∀ z,
    ‖iteratedPartialDeriv τ g z‖ ≤ ‖iteratedFDeriv ℝ τ.length g z‖
  | [], g, _, z => by show ‖g z‖ ≤ ‖iteratedFDeriv ℝ 0 g z‖; rw [norm_iteratedFDeriv_zero]
  | b :: τ, g, hg, z => (norm_iteratedPartialDeriv_le_norm_iteratedFDeriv τ _ (contDiff_partialDeriv b hg) z).trans (norm_iteratedFDeriv_partialDeriv_le b hg _ z)

theorem integrable_norm_sq_of_hasCompactSupport {g : ℂ → A} (hg : Continuous g) (hgs : HasCompactSupport g) :
    Integrable (fun z => ‖g z‖ ^ 2) :=
  (hg.norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hgs fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])

end

end MonopoleEquations.PlanarIteratedPartialDerivSum
