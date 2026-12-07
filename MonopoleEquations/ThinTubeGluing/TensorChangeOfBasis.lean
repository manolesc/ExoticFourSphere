import MonopoleEquations.BubblingCompactness.ScaleWeightedJetBounds
noncomputable section
namespace MonopoleEquations
namespace CovariantJetEquivariance

noncomputable def tensorChangeOfBasis {M : Type} [AddCommMonoid M] [Module ℝ M] (o : Fin 4 → Fin 4 → ℝ) :
    List (Fin 4) → (List (Fin 4) → M) → M
  | [], f => f []
  | i :: I, f => ∑ j, o j i • tensorChangeOfBasis o I (fun J => f (j :: J))

section
variable {M M' : Type} [AddCommMonoid M] [Module ℝ M] [AddCommMonoid M'] [Module ℝ M']
  (o : Fin 4 → Fin 4 → ℝ)

theorem tensorChangeOfBasis_nil (f : List (Fin 4) → M) : tensorChangeOfBasis o [] f = f [] := rfl
theorem tensorChangeOfBasis_cons (i : Fin 4) (I : List (Fin 4)) (f : List (Fin 4) → M) :
    tensorChangeOfBasis o (i :: I) f = ∑ j, o j i • tensorChangeOfBasis o I (fun J => f (j :: J)) := rfl

theorem tensorChangeOfBasis_map (L : M →ₗ[ℝ] M') : ∀ (I : List (Fin 4)) (f : List (Fin 4) → M),
    tensorChangeOfBasis o I (fun J => L (f J)) = L (tensorChangeOfBasis o I f)
  | [], f => rfl
  | i :: I, f => by
    simp only [tensorChangeOfBasis_cons, map_sum, map_smul]
    congr 1; funext j; congr 1
    exact tensorChangeOfBasis_map L I (fun J => f (j :: J))

theorem tensorChangeOfBasis_add : ∀ (I : List (Fin 4)) (f g : List (Fin 4) → M),
    tensorChangeOfBasis o I (fun J => f J + g J) = tensorChangeOfBasis o I f + tensorChangeOfBasis o I g
  | [], f, g => rfl
  | i :: I, f, g => by
    simp only [tensorChangeOfBasis_cons, ← Finset.sum_add_distrib, ← smul_add]
    congr 1; funext j; congr 1
    exact tensorChangeOfBasis_add I (fun J => f (j :: J)) (fun J => g (j :: J))

theorem tensorChangeOfBasis_smul (c : ℝ) : ∀ (I : List (Fin 4)) (f : List (Fin 4) → M),
    tensorChangeOfBasis o I (fun J => c • f J) = c • tensorChangeOfBasis o I f
  | [], f => rfl
  | i :: I, f => by
    simp only [tensorChangeOfBasis_cons, Finset.smul_sum]
    congr 1; funext j
    rw [tensorChangeOfBasis_smul c I (fun J => f (j :: J)), smul_comm]

theorem tensorChangeOfBasis_sum {κ : Type} (S : Finset κ) : ∀ (I : List (Fin 4)) (f : κ → List (Fin 4) → M),
    tensorChangeOfBasis o I (fun J => ∑ a ∈ S, f a J) = ∑ a ∈ S, tensorChangeOfBasis o I (f a)
  | [], f => rfl
  | i :: I, f => by
    simp only [tensorChangeOfBasis_cons]
    rw [Finset.sum_comm]
    congr 1; funext j
    rw [tensorChangeOfBasis_sum S I (fun a J => f a (j :: J)), Finset.smul_sum]
end

theorem norm_tensorChangeOfBasis_le {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] (o : Fin 4 → Fin 4 → ℝ)
    (ho : ∀ j i, |o j i| ≤ 1) (B : ℝ) : ∀ (I : List (Fin 4)) (f : List (Fin 4) → M),
    (∀ J : List (Fin 4), J.length = I.length → ‖f J‖ ≤ B) → ‖tensorChangeOfBasis o I f‖ ≤ 4 ^ I.length * B
  | [], f, hf => by simpa [tensorChangeOfBasis_nil] using hf [] rfl
  | i :: I, f, hf => by
    rw [tensorChangeOfBasis_cons]
    have hT : ∀ j, ‖tensorChangeOfBasis o I (fun J => f (j :: J))‖ ≤ 4 ^ I.length * B := fun j =>
      norm_tensorChangeOfBasis_le o ho B I (fun J => f (j :: J)) (fun J hJ => hf (j :: J) (by simp [hJ]))
    calc ‖∑ j, o j i • tensorChangeOfBasis o I (fun J => f (j :: J))‖
        ≤ ∑ j, ‖o j i • tensorChangeOfBasis o I (fun J => f (j :: J))‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 4, 4 ^ I.length * B := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          calc |o j i| * ‖tensorChangeOfBasis o I (fun J => f (j :: J))‖ ≤ 1 * ‖tensorChangeOfBasis o I (fun J => f (j :: J))‖ :=
                mul_le_mul_of_nonneg_right (ho j i) (norm_nonneg _)
            _ ≤ 4 ^ I.length * B := by rw [one_mul]; exact hT j
      _ = 4 ^ (i :: I).length * B := by
          simp [List.length_cons, pow_succ]; ring

theorem hasFDerivAt_tensorChangeOfBasis {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M] (o : Fin 4 → Fin 4 → ℝ) {y : E} :
    ∀ (I : List (Fin 4)) (g : List (Fin 4) → E → M) (g' : List (Fin 4) → E →L[ℝ] M),
    (∀ J, HasFDerivAt (g J) (g' J) y) → HasFDerivAt (fun z => tensorChangeOfBasis o I (fun J => g J z)) (tensorChangeOfBasis o I g') y
  | [], g, g', h => by simpa [tensorChangeOfBasis_nil] using h []
  | i :: I, g, g', h => by
    simp only [tensorChangeOfBasis_cons]
    exact HasFDerivAt.fun_sum fun j _ =>
      (hasFDerivAt_tensorChangeOfBasis o I (fun J => g (j :: J)) (fun J => g' (j :: J)) (fun J => h (j :: J))).const_smul (o j i)

end CovariantJetEquivariance
end MonopoleEquations
