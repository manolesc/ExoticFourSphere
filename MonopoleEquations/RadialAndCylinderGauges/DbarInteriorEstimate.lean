import MonopoleEquations.RadialAndCylinderGauges.DbarIteratedDerivativePointwiseBounds
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace NonlinearDbarRegularity
open PlanarFieldEquations

def DbarInteriorEstimate (ρ ρ' C : ℝ) : Prop := ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E], ∀ J : E →L[ℝ] E, IsOrthogonalComplexStructure J → ∀ (z₀ : ℂ) (f : ℂ → E),
  ContDiffOn ℝ ∞ f (ball z₀ ρ') → ∀ M, 0 ≤ M →
  ((∀ p ∈ ({fun z => ‖f z‖ ^ 2, fun z => ‖dbar J f z‖ ^ 2} : Set (ℂ → ℝ)),
      IntegrableOn p (ball z₀ ρ') ∧ ∫ z in ball z₀ ρ', p z ≤ M) →
    ∫ z in ball z₀ ρ, iteratedFDerivNorm 1 f z ^ 2 ≤ C * M ∧ ∫ z in ball z₀ ρ, ‖f z‖ ^ 4 ≤ C * M ^ 2) ∧
  ((∀ p ∈ ({fun z => ‖f z‖ ^ 4, fun z => ‖dbar J f z‖ ^ 4} : Set (ℂ → ℝ)),
      IntegrableOn p (ball z₀ ρ') ∧ ∫ z in ball z₀ ρ', p z ≤ M) →
    ∀ z ∈ ball z₀ ρ, ‖f z‖ ^ 4 ≤ C * M)

theorem exists_dbarInteriorEstimate (hD : DbarInteriorEstimates) {ρ ρ' : ℝ} (h0 : 0 < ρ) (h1 : ρ < ρ') : ∃ C, DbarInteriorEstimate ρ ρ' C := hD ρ ρ' h0 h1

theorem forall_mem_pair_integrableOn_and_integral_le {p1 p2 : ℂ → ℝ} {S : Set ℂ} {M : ℝ} (h1 : IntegrableOn p1 S ∧ ∫ z in S, p1 z ≤ M)
    (h2 : IntegrableOn p2 S ∧ ∫ z in S, p2 z ≤ M) :
    ∀ p ∈ ({p1, p2} : Set (ℂ → ℝ)), IntegrableOn p S ∧ ∫ z in S, p z ≤ M := by
  intro p hp
  rcases hp with rfl | hp
  · exact h1
  · rw [mem_singleton_iff] at hp; subst hp; exact h2

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem integral_sq_deriv_and_pow_four_le {ρ ρ' Cd M : ℝ} (hCd : DbarInteriorEstimate ρ ρ' Cd) (J : E →L[ℝ] E) (hJ : IsOrthogonalComplexStructure J) (z₀ : ℂ)
    (g : ℂ → E) (hg : ContDiffOn ℝ ∞ g (ball z₀ ρ')) (hM : 0 ≤ M)
    (i1 : IntegrableOn (fun z => ‖g z‖ ^ 2) (ball z₀ ρ')) (b1 : ∫ z in ball z₀ ρ', ‖g z‖ ^ 2 ≤ M)
    (i2 : IntegrableOn (fun z => ‖dbar J g z‖ ^ 2) (ball z₀ ρ'))
    (b2 : ∫ z in ball z₀ ρ', ‖dbar J g z‖ ^ 2 ≤ M) :
    ∫ z in ball z₀ ρ, iteratedFDerivNorm 1 g z ^ 2 ≤ max Cd 0 * M ∧ ∫ z in ball z₀ ρ, ‖g z‖ ^ 4 ≤ max Cd 0 * M ^ 2 := by
  have h := (hCd E J hJ z₀ g hg M hM).1 (forall_mem_pair_integrableOn_and_integral_le ⟨i1, b1⟩ ⟨i2, b2⟩)
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM),
    h.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩

theorem norm_le_of_integral_pow_four_le {ρ ρ' Cd M : ℝ} (hCd : DbarInteriorEstimate ρ ρ' Cd) (J : E →L[ℝ] E) (hJ : IsOrthogonalComplexStructure J) (z₀ : ℂ)
    (g : ℂ → E) (hg : ContDiffOn ℝ ∞ g (ball z₀ ρ')) (hM : 0 ≤ M)
    (i1 : IntegrableOn (fun z => ‖g z‖ ^ 4) (ball z₀ ρ')) (b1 : ∫ z in ball z₀ ρ', ‖g z‖ ^ 4 ≤ M)
    (i2 : IntegrableOn (fun z => ‖dbar J g z‖ ^ 4) (ball z₀ ρ'))
    (b2 : ∫ z in ball z₀ ρ', ‖dbar J g z‖ ^ 4 ≤ M) :
    ∀ z ∈ ball z₀ ρ, ‖g z‖ ≤ max 1 (max Cd 0 * M) := by
  have h := (hCd E J hJ z₀ g hg M hM).2 (forall_mem_pair_integrableOn_and_integral_le ⟨i1, b1⟩ ⟨i2, b2⟩)
  intro z hz
  exact le_max_one_of_pow_four_le (norm_nonneg _) ((h z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM))
end

theorem setIntegral_ball_le_of_le_add_mul {z₀ : ℂ} {r A B C : ℝ} {φ ψ χ : ℂ → ℝ} (hφ : IntegrableOn φ (ball z₀ r))
    (hψ : IntegrableOn ψ (ball z₀ r)) (hχ : IntegrableOn χ (ball z₀ r))
    (h : ∀ z ∈ ball z₀ r, φ z ≤ A + B * ψ z + C * χ z) :
    ∫ z in ball z₀ r, φ z ≤ A * discArea r + B * (∫ z in ball z₀ r, ψ z) + C * (∫ z in ball z₀ r, χ z) := by
  have hA : IntegrableOn (fun _ => A) (ball z₀ r) := integrableOn_const measure_ball_lt_top.ne
  have hI : IntegrableOn (fun z => A + B * ψ z + C * χ z) (ball z₀ r) :=
    (hA.add (hψ.const_mul B)).add (hχ.const_mul C)
  calc ∫ z in ball z₀ r, φ z ≤ ∫ z in ball z₀ r, (A + B * ψ z + C * χ z) :=
        setIntegral_mono_on hφ hI measurableSet_ball h
    _ = A * discArea r + B * (∫ z in ball z₀ r, ψ z) + C * (∫ z in ball z₀ r, χ z) := by
      rw [integral_add (f := fun z => A + B * ψ z) (g := fun z => C * χ z) (hA.add (hψ.const_mul B))
          (hχ.const_mul C), integral_add (f := fun _ => A) (g := fun z => B * ψ z) hA (hψ.const_mul B),
        integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm _ A, discArea,
        Measure.real, Measure.real, Measure.addHaar_ball_center]

theorem setIntegral_ball_le_of_le_mul_sum {ι : Type} [Fintype ι] {z₀ : ℂ} {r c B : ℝ} {φ : ℂ → ℝ} {g : ι → ℂ → ℝ}
    (hφ : IntegrableOn φ (ball z₀ r)) (hg : ∀ τ, IntegrableOn (g τ) (ball z₀ r)) (hc : 0 ≤ c)
    (h : ∀ z ∈ ball z₀ r, φ z ≤ c * ∑ τ, g τ z) (hb : ∀ τ, ∫ z in ball z₀ r, g τ z ≤ B) :
    ∫ z in ball z₀ r, φ z ≤ c * ((Fintype.card ι : ℝ) * B) := by
  have hI : IntegrableOn (fun z => c * ∑ τ, g τ z) (ball z₀ r) :=
    (integrable_finsetSum _ (fun τ _ => hg τ)).const_mul c
  calc ∫ z in ball z₀ r, φ z ≤ ∫ z in ball z₀ r, c * ∑ τ, g τ z :=
        setIntegral_mono_on hφ hI measurableSet_ball h
    _ = c * ∑ τ, ∫ z in ball z₀ r, g τ z := by
        rw [integral_const_mul, integral_finsetSum _ (fun τ _ => hg τ)]
    _ ≤ c * ∑ _τ : ι, B := by gcongr with τ; exact hb τ
    _ = c * ((Fintype.card ι : ℝ) * B) := by simp

theorem card_fun_fin_bool (n : ℕ) : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp

end NonlinearDbarRegularity
end MonopoleEquations
