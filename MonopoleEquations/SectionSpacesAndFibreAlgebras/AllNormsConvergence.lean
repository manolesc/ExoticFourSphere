import MonopoleEquations.ThickenedFiniteIndexSystems.ThickenedZeroSetRegionLifts
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ThickeningSmoothConvergence

section
variable {S ι : Type} [AddCommGroup S] [Module ℝ S] [Fact ContinuousExtensionProperties] {σ : InnerProductScale S} {l : Filter ι}
theorem tendsto_norm_sub_iff_tendsto_level {u : ι → S} {v : S} (m : ℕ) :
    Tendsto (fun n => σ.levelNorm m (u n - v)) l (𝓝 0) ↔ Tendsto (fun n => σ.toCompletedLevel m (u n)) l (𝓝 (σ.toCompletedLevel m v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero (f := fun n => σ.toCompletedLevel m (u n))]
  simp only [← map_sub, ((Fact.out : ContinuousExtensionProperties) S σ S σ m m).1]
theorem tendsto_level_of_tendstoInAllNorms {u : ι → S} {v : S} (h : σ.TendstoInAllNorms l u v) (m : ℕ) :
    Tendsto (fun n => σ.toCompletedLevel m (u n)) l (𝓝 (σ.toCompletedLevel m v)) := (tendsto_norm_sub_iff_tendsto_level m).1 (h m)
theorem tendstoInAllNorms_of_tendsto_level_of_ge {u : ι → S} {v : S} (h : ∀ m, 7 ≤ m → Tendsto (fun n => σ.toCompletedLevel m (u n)) l (𝓝 (σ.toCompletedLevel m v))) :
    σ.TendstoInAllNorms l u v := fun m =>
  squeeze_zero (fun _ => Real.sqrt_nonneg _)
    (fun n => ((Fact.out : ContinuousExtensionProperties) S σ S σ (m + 7) m).2.2.2.2.1 _ (by omega))
    ((tendsto_norm_sub_iff_tendsto_level (m + 7)).2 (h _ (by omega)))
end

variable {SX SY SL SA ST SF SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SF] [Module ℝ SF] [AddCommGroup SP] [Module ℝ SP] {N q : ℕ}

theorem tendstoInAllNorms_apply_of_tendsto [Fact ContinuousExtensionProperties] [Fact ExistsLevelCompletion] [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionExtendsSmoothData] {𝒮 : ScaledGaugeSystem SX SY SL SA ST}
    (hV : 𝒮.IsAdmissible) {ι : Type} {l : Filter ι} {t : ι → ℝ} {t₀ : ℝ} {u : ι → SX} {u₀ : SX}
    (ht : Tendsto t l (𝓝 t₀)) (hu : 𝒮.configScale.TendstoInAllNorms l u u₀) :
    𝒮.equationScale.TendstoInAllNorms l (fun n => 𝒮.equation (t n) (u n)) (𝒮.equation t₀ u₀) := by
  refine tendstoInAllNorms_of_tendsto_level_of_ge fun k hk => ?_
  obtain ⟨G, _, 𝒢, val, hR⟩ := (Fact.out : ExistsLevelCompletion) SX SY SL SA ST 𝒮 hV k hk univ
  have hP := (Fact.out : LevelCompletionGlobalAxioms) SX SY SL SA ST 𝒮 hV k hk univ G 𝒢 val hR
  have hv := ((Fact.out : LevelCompletionExtendsSmoothData) SX SY SL SA ST 𝒮 hV k hk univ G 𝒢 val hR).2.2.2.2
  simp only [← fun t u => (hv t u).1]
  exact (hP.contDiff_fieldEquation.continuous.tendsto (t₀, 𝒮.configScale.toCompletedLevel (k + 1) u₀)).comp (ht.prodMk_nhds (tendsto_level_of_tendstoInAllNorms hu _))

theorem innerProduct_sum_smul_right (Θ : ThickeningData SX SY SA SF SP N) (t : ℝ) (ξ : SF × RealCoordinateSpace N × RealCoordinateSpace N) {r : ℕ} (c : Fin r → ℝ)
    (χ : Fin r → SF × RealCoordinateSpace N × RealCoordinateSpace N) : Θ.innerProduct t ξ (∑ a, c a • χ a) = ∑ a, c a * Θ.innerProduct t ξ (χ a) := by
  simp only [ThickeningData.innerProduct, Prod.fst_sum, Prod.snd_sum, map_sum, inner_sum, Prod.smul_fst, Prod.smul_snd,
    map_smul, inner_smul_right, smul_eq_mul, mul_add, Finset.sum_add_distrib]

theorem innerProduct_sum_smul_left (Θ : ThickeningData SX SY SA SF SP N) (t : ℝ) (ξ : SF × RealCoordinateSpace N × RealCoordinateSpace N) {r : ℕ} (c : Fin r → ℝ)
    (χ : Fin r → SF × RealCoordinateSpace N × RealCoordinateSpace N) : Θ.innerProduct t (∑ a, c a • χ a) ξ = ∑ a, c a * Θ.innerProduct t (χ a) ξ := by
  simp only [ThickeningData.innerProduct, Prod.fst_sum, Prod.snd_sum, map_sum, sum_inner, Prod.smul_fst, Prod.smul_snd,
    map_smul, real_inner_smul_left, smul_eq_mul, mul_add, Finset.sum_add_distrib, LinearMap.sum_apply,
    LinearMap.smul_apply]

theorem innerProduct_self_eq_norm_sq_of_frame (Θ : ThickeningData SX SY SA SF SP N) {t : ℝ} {u : SX} {r : ℕ} {χ : Fin r → SF × RealCoordinateSpace N × RealCoordinateSpace N}
    (hχ : Θ.IsOrthonormalKernelFrame t u χ) {ξ : SF × RealCoordinateSpace N × RealCoordinateSpace N} (hξ : Θ.kernelOperator t u ξ = 0) (v : EuclideanSpace ℝ (Fin r))
    (hv : ∀ a, v a = Θ.innerProduct t ξ (χ a)) : Θ.innerProduct t ξ ξ = ‖v‖ ^ 2 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hχ.2.2 ξ hξ)
  have h1 : ∀ a, v a = c a := fun a => by
    rw [hv, ← hc, innerProduct_sum_smul_left]; simp [hχ.2.1]
  have h2 : Θ.innerProduct t ξ ξ = ∑ a, c a * v a := by
    conv_lhs => rw [show Θ.innerProduct t ξ ξ = Θ.innerProduct t ξ (∑ a, c a • χ a) by rw [hc]]
    rw [innerProduct_sum_smul_right]; simp only [hv]
  rw [h2, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun a _ => by rw [h1]; ring

theorem exists_Ioo_subset_of_Icc_subset {J : Set ℝ} (hJ : IsOpen J) (h : Icc (0 : ℝ) 1 ⊆ J) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' > 0, δ' ≤ δ ∧ Ioo (-δ') (1 + δ') ⊆ J := by
  obtain ⟨a, ha, h0⟩ := Metric.isOpen_iff.1 hJ 0 (h ⟨le_rfl, zero_le_one⟩)
  obtain ⟨b, hb, h1⟩ := Metric.isOpen_iff.1 hJ 1 (h ⟨zero_le_one, le_rfl⟩)
  refine ⟨min δ (min a b), by positivity, min_le_left _ _, fun x hx => ?_⟩
  have e1 : min δ (min a b) ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have e2 : min δ (min a b) ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  rcases lt_or_ge x 0 with h2 | h2
  · apply h0; rw [Real.ball_eq_Ioo]; constructor <;> linarith [hx.1]
  rcases le_or_gt x 1 with h3 | h3
  · exact h ⟨h2, h3⟩
  · apply h1; rw [Real.ball_eq_Ioo]; constructor <;> linarith [hx.2]

end ThickeningSmoothConvergence
end MonopoleEquations
