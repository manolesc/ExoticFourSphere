import MonopoleEquations.ThinTubeGluing.CotangentTensorFrameExpansion
open scoped Topology RealInnerProductSpace ContDiff ENNReal
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations.CovariantJetNormEstimates

section
variable {A A' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A'] [NormedSpace ℝ A']

theorem jetNormSq_zero (f : RealFourSpace → A) (x : RealFourSpace) : jetNormSq 0 f x = ‖f x‖ ^ 2 := by
  simp [jetNormSq]

theorem jetNormSq_nonneg (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) : 0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem jetNormSq_mono {k m : ℕ} (h : k ≤ m) (f : RealFourSpace → A) (x : RealFourSpace) : jetNormSq k f x ≤ jetNormSq m f x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun _ _ _ => by positivity

theorem jetNormSq_succ (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) :
    jetNormSq (k + 1) f x = ‖f x‖ ^ 2 + jetNormSq k (fderiv ℝ f) x := by
  simp only [jetNormSq]
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_iteratedFDeriv_fderiv]

theorem jetNormSq_comp_le (k : ℕ) (L : A →L[ℝ] A') (G : RealFourSpace → A) (x : RealFourSpace) (hG : ContDiffAt ℝ ∞ G x) :
    jetNormSq k (L ∘ G) x ≤ ‖L‖ ^ 2 * jetNormSq k G x := by
  simp only [jetNormSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [L.iteratedFDeriv_comp_left hG (by exact_mod_cast le_top), ← mul_pow]
  gcongr
  exact L.norm_compContinuousMultilinearMap_le _

theorem jetNormSq_congr_of_eventuallyEq {f g : RealFourSpace → A} {x : RealFourSpace} (h : f =ᶠ[𝓝 x] g) (k : ℕ) : jetNormSq k f x = jetNormSq k g x := by
  simp only [jetNormSq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]
end

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem exists_jetNormSq_succ_le_covariantDeriv_add_jetNormSq [Fact LocalJetEstimates] (K U : Set RealFourSpace) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (e : Frame) (he : e.IsSmoothOn U) (Γ : Connection W) (hΓ : ContDiffOn ℝ ∞ Γ U) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ ξ : RealFourSpace → W, ContDiffOn ℝ ∞ ξ U → ∀ x ∈ K,
      jetNormSq (k + 1) ξ x ≤ C * (jetNormSq k (covariantDeriv e Γ ξ) x + jetNormSq k ξ x) := by
  have JC := (Fact.out : LocalJetEstimates)
  obtain ⟨CT, hCT⟩ := (JC (CotangentTensor W) (CotangentTensor W) W K U k hK hU hKU).1 (fun y => toCotangentTensor W ∘L frameDerivExpansion e W y)
    (contDiffOn_const.clm_comp (contDiffOn_frameDerivExpansion he))
  obtain ⟨CS, hCS⟩ := (JC W (CotangentTensor W) W K U k hK hU hKU).1 (fun y => -(toCotangentTensor W ∘L frameConnectionExpansion e Γ y))
    ((contDiffOn_const.clm_comp (contDiffOn_frameConnectionExpansion he hΓ)).neg)
  refine ⟨1 + ‖ofCotangentTensor W‖ ^ 2 * 2 * (|CT| + |CS|), by positivity, fun ξ hξ x hxK => ?_⟩
  have hx : x ∈ U := hKU hxK
  have hcov := contDiffOn_covariantDeriv he hΓ hξ
  set f1 : RealFourSpace → CotangentTensor W := fun y => (toCotangentTensor W ∘L frameDerivExpansion e W y) (covariantDeriv e Γ ξ y) with hf1
  set f2 : RealFourSpace → CotangentTensor W := fun y => (-(toCotangentTensor W ∘L frameConnectionExpansion e Γ y)) (ξ y) with hf2
  have hs1 : ContDiffOn ℝ ∞ f1 U := (contDiffOn_const.clm_comp (contDiffOn_frameDerivExpansion he)).clm_apply hcov
  have hs2 : ContDiffOn ℝ ∞ f2 U := (contDiffOn_const.clm_comp (contDiffOn_frameConnectionExpansion he hΓ)).neg.clm_apply hξ
  have heq : (toCotangentTensor W) ∘ fderiv ℝ ξ =ᶠ[𝓝 x] f1 + f2 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    simp [fderiv_eq_frameDerivExpansion_sub_frameConnectionExpansion he hy Γ ξ, f1, f2, sub_eq_add_neg]
  have hΨ : fderiv ℝ ξ = (ofCotangentTensor W) ∘ ((toCotangentTensor W) ∘ fderiv ℝ ξ) := by
    funext y; simp [ofCotangentTensor_toCotangentTensor]
  have hG : ContDiffAt ℝ ∞ ((toCotangentTensor W) ∘ fderiv ℝ ξ) x :=
    ((toCotangentTensor W).contDiff.comp_contDiffOn (hξ.fderiv_of_isOpen hU (by simp))).contDiffAt (hU.mem_nhds hx)
  have h1 : jetNormSq k (fderiv ℝ ξ) x ≤ ‖ofCotangentTensor W‖ ^ 2 * jetNormSq k (f1 + f2) x := by
    rw [hΨ]
    refine (jetNormSq_comp_le k (ofCotangentTensor W) _ x hG).trans (le_of_eq ?_)
    rw [jetNormSq_congr_of_eventuallyEq heq]
  have h2 := ((JC (CotangentTensor W) (CotangentTensor W) W K U k hK hU hKU).2.2.2.2 f1 f2 hs1 hs2).2.1 x hx
  have h3 : jetNormSq k f1 x ≤ |CT| * jetNormSq k (covariantDeriv e Γ ξ) x :=
    (hCT _ hcov x hxK).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (jetNormSq_nonneg _ _ _))
  have h4 : jetNormSq k f2 x ≤ |CS| * jetNormSq k ξ x :=
    (hCS _ hξ x hxK).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (jetNormSq_nonneg _ _ _))
  have h5 : ‖ξ x‖ ^ 2 ≤ jetNormSq k ξ x := by rw [← jetNormSq_zero]; exact jetNormSq_mono (Nat.zero_le _) _ _
  have hc0 := jetNormSq_nonneg k (covariantDeriv e Γ ξ) x
  have hx0 := jetNormSq_nonneg k ξ x
  have hP : 0 ≤ ‖ofCotangentTensor W‖ ^ 2 := by positivity
  rw [jetNormSq_succ]
  have h6 : ‖ofCotangentTensor W‖ ^ 2 * jetNormSq k (f1 + f2) x ≤
      ‖ofCotangentTensor W‖ ^ 2 * (2 * (|CT| * jetNormSq k (covariantDeriv e Γ ξ) x) + 2 * (|CS| * jetNormSq k ξ x)) :=
    mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hP
  have h7 : ‖ofCotangentTensor W‖ ^ 2 * (2 * (|CT| * jetNormSq k (covariantDeriv e Γ ξ) x) + 2 * (|CS| * jetNormSq k ξ x)) ≤
      ‖ofCotangentTensor W‖ ^ 2 * 2 * (|CT| + |CS|) * (jetNormSq k (covariantDeriv e Γ ξ) x + jetNormSq k ξ x) := by
    have : 0 ≤ |CT| * jetNormSq k ξ x + |CS| * jetNormSq k (covariantDeriv e Γ ξ) x := by positivity
    nlinarith
  nlinarith

theorem exists_jetNormSq_succ_le_covariantDeriv_add_norm_sq [Fact LocalJetEstimates] (K U : Set RealFourSpace) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (e : Frame) (he : e.IsSmoothOn U) (Γ : Connection W) (hΓ : ContDiffOn ℝ ∞ Γ U) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ ξ : RealFourSpace → W, ContDiffOn ℝ ∞ ξ U → ∀ x ∈ K,
      jetNormSq (k + 1) ξ x ≤ C * (jetNormSq k (covariantDeriv e Γ ξ) x + ‖ξ x‖ ^ 2) := by
  induction k with
  | zero =>
    obtain ⟨C, hC, h⟩ := exists_jetNormSq_succ_le_covariantDeriv_add_jetNormSq K U hK hU hKU e he Γ hΓ 0
    exact ⟨C, hC, fun ξ hξ x hx => by simpa [jetNormSq_zero] using h ξ hξ x hx⟩
  | succ k ih =>
    obtain ⟨C, hC, h⟩ := exists_jetNormSq_succ_le_covariantDeriv_add_jetNormSq K U hK hU hKU e he Γ hΓ (k + 1)
    obtain ⟨C', hC', h'⟩ := ih
    refine ⟨C * (1 + C'), by positivity, fun ξ hξ x hx => ?_⟩
    have a1 := h ξ hξ x hx
    have a2 := h' ξ hξ x hx
    have a3 := jetNormSq_mono (Nat.le_succ k) (covariantDeriv e Γ ξ) x
    have a4 := jetNormSq_nonneg k (covariantDeriv e Γ ξ) x
    have a5 : 0 ≤ ‖ξ x‖ ^ 2 := by positivity
    have a6 : jetNormSq (k + 1) ξ x ≤ C' * (jetNormSq (k + 1) (covariantDeriv e Γ ξ) x + ‖ξ x‖ ^ 2) :=
      a2.trans (mul_le_mul_of_nonneg_left (by linarith) hC')
    calc jetNormSq (k + 1 + 1) ξ x ≤ C * (jetNormSq (k + 1) (covariantDeriv e Γ ξ) x + jetNormSq (k + 1) ξ x) := a1
      _ ≤ C * (jetNormSq (k + 1) (covariantDeriv e Γ ξ) x + C' * (jetNormSq (k + 1) (covariantDeriv e Γ ξ) x + ‖ξ x‖ ^ 2)) := by gcongr
      _ ≤ C * (1 + C') * (jetNormSq (k + 1) (covariantDeriv e Γ ξ) x + ‖ξ x‖ ^ 2) := by
        have : 0 ≤ C * (‖ξ x‖ ^ 2) := by positivity
        nlinarith

end MonopoleEquations.CovariantJetNormEstimates
