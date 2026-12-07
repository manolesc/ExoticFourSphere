import MonopoleEquations.SectionSpacesAndFibreAlgebras.GraphCompositionDerivatives
open scoped Topology ContDiff
open Set
noncomputable section
namespace MonopoleEquations
namespace GraphCompositionJetBounds

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

def IteratedFDerivCompBounded (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (K U : Set RealFourSpace) (T : Set Q) (m : ℕ)
    (s : ℝ) (j : ℕ) : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] (N : Q × RealFourSpace × W → A),
    ContDiffOn ℝ ∞ N (univ ×ˢ U ×ˢ univ) → ∃ C, 0 ≤ C ∧ ∀ p ∈ T, ∀ f : RealFourSpace → W,
    ContDiffOn ℝ ∞ f U → ∀ x ∈ K, (∀ i ≤ m - 4, ‖iteratedFDeriv ℝ i f x‖ ≤ s) → ∀ i ≤ j,
    ‖iteratedFDeriv ℝ i (fun y => N (p, y, f y)) x‖ ≤
      C * (1 + ∑ l ∈ Finset.range (i + 1), ‖iteratedFDeriv ℝ l f x‖)

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem iteratedFDerivCompBounded_zero {K U : Set RealFourSpace} {T : Set Q} {m : ℕ} {s : ℝ} (hT : IsCompact T) (hK : IsCompact K)
    (hKU : K ⊆ U) : IteratedFDerivCompBounded W K U T m s 0 := by
  intro A _ _ N hN
  obtain ⟨C0, hC0⟩ := (hT.prod (hK.prod (isCompact_closedBall (0 : W) s))).exists_bound_of_continuousOn
    (hN.continuousOn.mono fun z hz => ⟨mem_univ _, hKU hz.2.1, mem_univ _⟩)
  refine ⟨max C0 0, le_max_right _ _, fun p hp f hf x hx hb i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  have hfx : ‖f x‖ ≤ s := by simpa using hb 0 (Nat.zero_le _)
  have hS : 0 ≤ ∑ l ∈ Finset.range (0 + 1), ‖iteratedFDeriv ℝ l f x‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [norm_iteratedFDeriv_zero]
  calc ‖N (p, x, f x)‖ ≤ C0 := hC0 _ ⟨hp, hx, mem_closedBall_zero_iff.2 hfx⟩
    _ ≤ max C0 0 := le_max_left _ _
    _ ≤ max C0 0 * (1 + ∑ l ∈ Finset.range (0 + 1), ‖iteratedFDeriv ℝ l f x‖) :=
      le_mul_of_one_le_right (le_max_right _ _) (by linarith)

theorem mul_le_of_le_one_add_of_le_or {a b C2 s S T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hC2 : 0 ≤ C2) (hs : 0 ≤ s)
    (hT : 0 ≤ T) (hTS : T ≤ S) (haT : a ≤ C2 * (1 + T))
    (h : b ≤ s ∨ (T ≤ 4 * s ∧ b ≤ S)) : a * b ≤ C2 * (1 + 5 * s) * (1 + S) := by
  rcases h with h | ⟨h1, h2⟩
  · calc a * b ≤ (C2 * (1 + S)) * s :=
          mul_le_mul (haT.trans (by nlinarith)) h hb (mul_nonneg hC2 (by linarith))
      _ ≤ C2 * (1 + 5 * s) * (1 + S) := by nlinarith [mul_nonneg hC2 hs, mul_nonneg hC2 (hT.trans hTS)]
  · calc a * b ≤ (C2 * (1 + 4 * s)) * (1 + S) :=
          mul_le_mul (haT.trans (by nlinarith)) (by linarith) hb (mul_nonneg hC2 (by linarith))
      _ ≤ C2 * (1 + 5 * s) * (1 + S) := by nlinarith [mul_nonneg hC2 hs, mul_nonneg hC2 (hT.trans hTS)]

end GraphCompositionJetBounds
end MonopoleEquations
