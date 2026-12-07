import MonopoleEquations.RadialAndCylinderGauges.DbarComplexCoordinateBounds
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace NonlinearDbarRegularity
open PlanarFieldEquations

theorem natCast_le_top (n : ℕ) : ((n : ℕ) : ℕ∞ω) ≤ ∞ := by norm_cast; exact le_top

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem iteratedFDerivNorm_eq_norm_iteratedFDerivWithin {U : Set ℂ} (hU : IsOpen U) (g : ℂ → F) (n : ℕ) {z : ℂ} (hz : z ∈ U) :
    iteratedFDerivNorm n g z = ‖iteratedFDerivWithin ℝ n g U z‖ := by
  rw [iteratedFDerivWithin_of_isOpen n hU hz]

theorem continuousOn_iteratedFDerivNorm {U : Set ℂ} (hU : IsOpen U) {g : ℂ → F} (hg : ContDiffOn ℝ ∞ g U) (k : ℕ) :
    ContinuousOn (fun z => iteratedFDerivNorm k g z) U :=
  ((hg.continuousOn_iteratedFDerivWithin (m := k) (natCast_le_top k) hU.uniqueDiffOn).norm).congr
    (fun z hz => iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU g k hz)

theorem iteratedFDerivNorm_congr_of_eqOn {U : Set ℂ} (hU : IsOpen U) {g h : ℂ → F} (hgh : EqOn g h U) (n : ℕ) {z : ℂ}
    (hz : z ∈ U) : iteratedFDerivNorm n g z = iteratedFDerivNorm n h z := by
  have h1 : g =ᶠ[𝓝 z] h := Filter.eventually_of_mem (hU.mem_nhds hz) hgh
  rw [iteratedFDerivNorm, iteratedFDerivNorm, (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) h1 n).eq_of_nhds]

theorem iteratedFDerivNorm_bilinear_le {F1 F2 : Type} [NormedAddCommGroup F1] [NormedSpace ℝ F1] [NormedAddCommGroup F2]
    [NormedSpace ℝ F2] (B : F1 →L[ℝ] F2 →L[ℝ] F) {U : Set ℂ} (hU : IsOpen U) {u : ℂ → F1}
    {v : ℂ → F2} (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) {z : ℂ} (hz : z ∈ U) (n : ℕ)
    {β S : ℝ} (hβ : ‖B‖ ≤ β) (hS : 0 ≤ S) (h : ∀ k, (k < n ∨ k = 0) → iteratedFDerivNorm k u z ≤ S ∧ iteratedFDerivNorm k v z ≤ S) :
    iteratedFDerivNorm n (fun y => B (u y) (v y)) z ≤ β * 2 ^ n * (S * iteratedFDerivNorm n u z + S * iteratedFDerivNorm n v z + S ^ 2) := by
  have h1 := B.norm_iteratedFDerivWithin_le_of_bilinear hu hv hU.uniqueDiffOn hz (natCast_le_top n)
  rw [← iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU _ n hz] at h1
  simp only [← iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU _ _ hz] at h1
  set T := S * iteratedFDerivNorm n u z + S * iteratedFDerivNorm n v z + S ^ 2 with hT
  have hun : 0 ≤ iteratedFDerivNorm n u z := norm_nonneg _
  have hvn : 0 ≤ iteratedFDerivNorm n v z := norm_nonneg _
  have hterm : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedFDerivNorm i u z * iteratedFDerivNorm (n - i) v z ≤
      (n.choose i : ℝ) * T := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hu0 : 0 ≤ iteratedFDerivNorm i u z := norm_nonneg _
    have hv0 : 0 ≤ iteratedFDerivNorm (n - i) v z := norm_nonneg _
    by_cases hin : i = n
    · subst hin
      have := (h 0 (Or.inr rfl)).2
      simp only [Nat.sub_self] at *
      nlinarith
    · by_cases hi0 : i = 0
      · subst hi0
        have := (h 0 (Or.inr rfl)).1
        simp only [Nat.sub_zero] at *
        nlinarith
      · have a1 := (h i (Or.inl (by omega))).1
        have a2 := (h (n - i) (Or.inl (by omega))).2
        have : iteratedFDerivNorm i u z * iteratedFDerivNorm (n - i) v z ≤ S * S := mul_le_mul a1 a2 hv0 hS
        nlinarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul] at hsum
  have hc : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hc] at hsum
  have hs0 : 0 ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedFDerivNorm i u z * iteratedFDerivNorm (n - i) v z :=
    Finset.sum_nonneg (fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (norm_nonneg _))
  calc _ ≤ ‖B‖ * _ := h1
    _ ≤ β * (2 ^ n * T) := mul_le_mul hβ hsum hs0 ((norm_nonneg _).trans hβ)
    _ = _ := by ring

theorem iteratedFDerivNorm_smul_le {U : Set ℂ} (hU : IsOpen U) {φ : ℂ → ℝ} {R : ℂ → F} (hφ : ContDiffOn ℝ ∞ φ U)
    (hR : ContDiffOn ℝ ∞ R U) {z : ℂ} (hz : z ∈ U) (n : ℕ) {P S : ℝ} (hP : 0 ≤ P) (hS : 0 ≤ S)
    (hφb : ∀ k, iteratedFDerivNorm k φ z ≤ P) (hRb : ∀ k < n, iteratedFDerivNorm k R z ≤ S) :
    iteratedFDerivNorm n (fun y => φ y • R y) z ≤ P * 2 ^ n * (iteratedFDerivNorm n R z + S) := by
  have h1 := norm_iteratedFDerivWithin_smul_le hφ hR hU.uniqueDiffOn hz (natCast_le_top n)
  rw [← iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU _ n hz] at h1
  simp only [← iteratedFDerivNorm_eq_norm_iteratedFDerivWithin hU _ _ hz] at h1
  have hRn : 0 ≤ iteratedFDerivNorm n R z := norm_nonneg _
  have hterm : ∀ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedFDerivNorm i φ z * iteratedFDerivNorm (n - i) R z ≤
      (n.choose i : ℝ) * (P * (iteratedFDerivNorm n R z + S)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hu0 : 0 ≤ iteratedFDerivNorm i φ z := norm_nonneg _
    have hv0 : 0 ≤ iteratedFDerivNorm (n - i) R z := norm_nonneg _
    have a1 := hφb i
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Nat.sub_zero] at *
      nlinarith
    · have a2 := hRb (n - i) (by omega)
      nlinarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul] at hsum
  have hc : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hc] at hsum
  calc _ ≤ _ := h1
    _ ≤ 2 ^ n * (P * (iteratedFDerivNorm n R z + S)) := hsum
    _ = _ := by ring

end

theorem iteratedFDerivNorm_affine_le (L : ℂ →L[ℝ] ℝ) (c : ℝ) (hL : ‖L‖ ≤ 1) (k : ℕ) (z : ℂ) :
    iteratedFDerivNorm k (fun y => L y + c) z ≤ max |L z + c| 1 := by
  rcases k with _ | m
  · rw [iteratedFDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact le_max_left _ _
  · have hfd : fderiv ℝ (fun y => L y + c) = fun _ => L := by
      funext y; rw [fderiv_add_const]; exact L.fderiv
    rw [iteratedFDerivNorm, ← norm_iteratedFDeriv_fderiv, hfd]
    rcases m with _ | m
    · rw [norm_iteratedFDeriv_zero]; exact hL.trans (le_max_right _ _)
    · rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
      exact (zero_le_one).trans (le_max_right _ _)

theorem iteratedFDerivNorm_neg_im_sub_le (z₀ z : ℂ) (ρ' : ℝ) (hz : z ∈ ball z₀ ρ') (k : ℕ) :
    iteratedFDerivNorm k (fun y : ℂ => -(y - z₀).im) z ≤ max ρ' 1 := by
  have he : (fun y : ℂ => -(y - z₀).im) = fun y => (-Complex.imCLM) y + z₀.im := by
    funext y; simp; ring
  rw [he]
  refine (iteratedFDerivNorm_affine_le _ _ (by rw [norm_neg, Complex.imCLM_norm]) k z).trans (max_le_max ?_ le_rfl)
  have : (-Complex.imCLM) z + z₀.im = -(z - z₀).im := by simp; ring
  rw [this, abs_neg]
  exact (Complex.abs_im_le_norm _).trans (by rw [← dist_eq_norm]; exact le_of_lt (mem_ball.1 hz))

end NonlinearDbarRegularity
end MonopoleEquations
