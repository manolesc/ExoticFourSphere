import MonopoleEquations.SectionSpacesAndFibreAlgebras.GraphCompositionJetBoundBase
open scoped Topology ContDiff
open Set
noncomputable section
namespace MonopoleEquations
namespace GraphCompositionJetBounds

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem iteratedFDerivCompBounded_succ {K U : Set RealFourSpace} {T : Set Q} {m j : ℕ} {s : ℝ} (hU : IsOpen U) (hKU : K ⊆ U)
    (hm : 8 ≤ m) (hj : j + 1 ≤ m) (hs : 0 ≤ s) (h : IteratedFDerivCompBounded W K U T m s j) :
    IteratedFDerivCompBounded W K U T m s (j + 1) := by
  intro A _ _ N hN
  obtain ⟨C0, hC0, h0⟩ := h A N hN
  obtain ⟨C1, hC1, h1⟩ := h (RealFourSpace →L[ℝ] A) (fderivBasePoint N) (contDiffOn_fderivBasePoint hU hN)
  obtain ⟨C2, hC2, h2⟩ := h (W →L[ℝ] A) (fderivFibre N) (contDiffOn_fderivFibre hU hN)
  set B := ContinuousLinearMap.compL ℝ RealFourSpace W A with hB
  have hBn : 0 ≤ ‖B‖ := norm_nonneg _
  have hM : 0 ≤ ‖B‖ * 2 ^ j * (C2 * (1 + 5 * s)) := by positivity
  refine ⟨C0 + C1 + ‖B‖ * 2 ^ j * (C2 * (1 + 5 * s)), by positivity,
    fun p hp f hf x hx hb i hi => ?_⟩
  have hxU := hKU hx
  have hS0 : 0 ≤ ∑ l ∈ Finset.range (i + 1), ‖iteratedFDeriv ℝ l f x‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  rcases (show i ≤ j ∨ i = j + 1 by omega) with hij | rfl
  · exact (h0 p hp f hf x hx hb i hij).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  set S := ∑ l ∈ Finset.range (j + 1 + 1), ‖iteratedFDeriv ℝ l f x‖ with hSdef
  have hsum : ∀ i' ≤ j + 1, ∑ l ∈ Finset.range (i' + 1), ‖iteratedFDeriv ℝ l f x‖ ≤ S :=
    fun i' hi' => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
      fun _ _ _ => norm_nonneg _
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have hA1 := contDiffOn_comp_graph (contDiffOn_fderivBasePoint hU hN) p hf
  have hA2 := contDiffOn_comp_graph (contDiffOn_fderivFibre hU hN) p hf
  have heq : fderiv ℝ (fun y => N (p, y, f y)) =ᶠ[𝓝 x]
      fun y => fderivBasePoint N (p, y, f y) + B (fderivFibre N (p, y, f y)) (fderiv ℝ f y) :=
    Filter.eventually_of_mem (hU.mem_nhds hxU) fun y hy => fderiv_comp_graph_eq hU hN p hf hy
  rw [← norm_iteratedFDeriv_fderiv, (heq.iteratedFDeriv ℝ j).eq_of_nhds]
  have hbil : ContDiffOn ℝ ∞ (fun y => B (fderivFibre N (p, y, f y)) (fderiv ℝ f y)) U :=
    (contDiffOn_const.clm_apply hA2).clm_apply hfd
  refine (norm_iteratedFDeriv_add_le hU hxU hA1 hbil j).trans ?_
  have t1 : ‖iteratedFDeriv ℝ j (fun y => fderivBasePoint N (p, y, f y)) x‖ ≤ C1 * (1 + S) :=
    (h1 p hp f hf x hx hb j le_rfl).trans
      (mul_le_mul_of_nonneg_left (by linarith [hsum j (by omega)]) hC1)
  have key : ∀ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i (fun y => fderivFibre N (p, y, f y)) x‖ *
      ‖iteratedFDeriv ℝ (j - i) (fderiv ℝ f) x‖ ≤ (j.choose i : ℝ) * (C2 * (1 + 5 * s) * (1 + S)) := by
    intro i hi
    have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [mul_assoc, norm_iteratedFDeriv_fderiv]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine mul_le_of_le_one_add_of_le_or (norm_nonneg _) (norm_nonneg _) hC2 hs
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hsum i (by omega))
      (h2 p hp f hf x hx hb i (by omega)) ?_
    by_cases hc : j - i + 1 ≤ m - 4
    · exact Or.inl (hb _ hc)
    · refine Or.inr ⟨?_, ?_⟩
      · calc ∑ l ∈ Finset.range (i + 1), ‖iteratedFDeriv ℝ l f x‖
              ≤ ∑ l ∈ Finset.range (i + 1), s :=
            Finset.sum_le_sum fun l hl => hb l (by have := Finset.mem_range.1 hl; omega)
          _ ≤ 4 * s := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have h4 : ((i + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : i + 1 ≤ 4)
            nlinarith
      · exact Finset.single_le_sum (f := fun l => ‖iteratedFDeriv ℝ l f x‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega))
  have t2 : ‖iteratedFDeriv ℝ j (fun y => B (fderivFibre N (p, y, f y)) (fderiv ℝ f y)) x‖ ≤
      ‖B‖ * 2 ^ j * (C2 * (1 + 5 * s)) * (1 + S) := by
    refine (norm_iteratedFDeriv_bilinear_le B hU hxU hA2 hfd j).trans ?_
    calc ‖B‖ * _ ≤ ‖B‖ * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (C2 * (1 + 5 * s) * (1 + S)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum key) hBn
      _ = ‖B‖ * 2 ^ j * (C2 * (1 + 5 * s)) * (1 + S) := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
  have hS1 : 0 ≤ 1 + S := by linarith
  calc _ ≤ C1 * (1 + S) + ‖B‖ * 2 ^ j * (C2 * (1 + 5 * s)) * (1 + S) := add_le_add t1 t2
    _ ≤ _ := by rw [add_mul, add_mul]; linarith [mul_nonneg hC0 hS1]

theorem iteratedFDerivCompBounded_of_le {K U : Set RealFourSpace} {T : Set Q} {m : ℕ} {s : ℝ} (hT : IsCompact T) (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (hm : 8 ≤ m) (hs : 0 ≤ s) : ∀ j ≤ m, IteratedFDerivCompBounded W K U T m s j := by
  intro j
  induction j with
  | zero => exact fun _ => iteratedFDerivCompBounded_zero hT hK hKU
  | succ j ih => exact fun hj => iteratedFDerivCompBounded_succ hU hKU hm hj hs (ih (by omega))

end GraphCompositionJetBounds
end MonopoleEquations
