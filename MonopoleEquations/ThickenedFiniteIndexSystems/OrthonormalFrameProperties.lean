import MonopoleEquations.ThickenedFiniteIndexSystems.LocalOrthonormalKernelFrame
open scoped Topology ContDiff RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace OrthonormalKernelFrame
open ParametrizedGaugeSystem EquivariantKernelBundle

theorem tendsto_clm_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℕ → E →L[ℝ] F} {x : ℕ → E} {f₀ : E →L[ℝ] F} {x₀ : E}
    (hf : Tendsto f atTop (𝓝 f₀)) (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n => f n (x n)) atTop (𝓝 (f₀ x₀)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.tendsto (f₀, x₀)).comp
    (hf.prodMk_nhds hx)

variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup H]
  [NormedSpace ℝ H] (Θ : EquivariantKernelBundle X Y G Λ H)

theorem exists_subseq_tendsto_of_mem_kernel_bounded [CompleteSpace Λ] [CompleteSpace H] (𝒢 : ParametrizedGaugeSystem X Y L L' G) {r : ℕ}
    (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (z : ℕ → ℝ × X) (ξ : ℕ → Λ) (z₀ : ℝ × X) (C : ℝ) (hz₀ : z₀ ∈ Θ.domain)
    (hz : Tendsto z atTop (𝓝 z₀))
    (hξ : ∀ n, Θ.kernelOperator (z n).1 (z n).2 (ξ n) = 0 ∧ Θ.innerProduct (z n).1 (ξ n) (ξ n) ≤ C) :
    ∃ (ψ : ℕ → ℕ) (ξ₀ : Λ), StrictMono ψ ∧ Tendsto (ξ ∘ ψ) atTop (𝓝 ξ₀) := by
  obtain ⟨N, φ, hN, hz₀N, -, hφs, hφf⟩ := exists_smooth_local_isOrthonormalKernelFrame Θ 𝒢 hΘ z₀ hz₀
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hz (hN.mem_nhds hz₀N))
  let a : ℕ → RealCoordinateSpace r := fun m => Θ.frameCoordinates (z (m + n₀)).1 (φ (z (m + n₀))) (ξ (m + n₀))
  have ha : ∀ m, a m ∈ Metric.closedBall (0 : RealCoordinateSpace r) (Real.sqrt C) := by
    intro m
    have h1 := (frame_frameCoordinates_and_norm_sq Θ (hφf _ (hn₀ _ (by omega))) (hξ (m + n₀)).1).2
    have h2 : ‖a m‖ ^ 2 ≤ C := h1 ▸ (hξ (m + n₀)).2
    have h3 := Real.abs_le_sqrt h2
    rw [abs_norm] at h3
    simpa using h3
  obtain ⟨b, -, ψ, hψ, hab⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall ha
  have hmono : StrictMono fun m => ψ m + n₀ := fun i j hij => by simpa using hψ hij
  refine ⟨fun m => ψ m + n₀, φ z₀ b, hmono, ?_⟩
  have hrep : ∀ m, ξ (ψ m + n₀) = φ (z (ψ m + n₀)) (a (ψ m)) := fun m =>
    ((frame_frameCoordinates_and_norm_sq Θ (hφf _ (hn₀ _ (by omega))) (hξ _).1).1).symm
  have hφc : ContinuousAt φ z₀ := (hφs.continuousOn).continuousAt (hN.mem_nhds hz₀N)
  have hzt : Tendsto (fun m => z (ψ m + n₀)) atTop (𝓝 z₀) := hz.comp hmono.tendsto_atTop
  have := tendsto_clm_apply (hφc.tendsto.comp hzt) hab
  refine this.congr fun m => ?_
  simp only [Function.comp_apply]
  exact (hrep m).symm

end OrthonormalKernelFrame
open OrthonormalKernelFrame

theorem orthonormalFrameProperties_holds : OrthonormalFrameProperties := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 h𝒢 Λ H _ _ _ _ _ _ Θ r hΘ
  refine ⟨fun z₀ hz₀ => exists_smooth_local_isOrthonormalKernelFrame Θ 𝒢 hΘ z₀ hz₀, ?_, contDiff_frameCoordinates Θ hΘ.contDiff_innerProduct, ?_⟩
  · intro t x φ hx h
    exact ⟨frameCoordinates_comp_frame Θ h, fun ξ hξ => frame_frameCoordinates_and_norm_sq Θ h hξ,
      isInvertible_prod_kernelOperator_frameCoordinates Θ h (hΘ.surjective_kernelOperator_and_finrank_ker t x hx).1, fun g => isOrthonormalKernelFrame_extensionAction_comp Θ 𝒢 hΘ hx h g,
      fun k hk => isOrthonormalKernelFrame_comp_unitary Θ h k hk, fun φ' h' => frameCoordinates_comp_mem_unitary Θ h h'⟩
  · intro z ξ z₀ C hz₀ hz hξ
    exact exists_subseq_tendsto_of_mem_kernel_bounded Θ 𝒢 hΘ z ξ z₀ C hz₀ hz hξ

instance instFactOrthonormalFrameProperties : Fact OrthonormalFrameProperties := ⟨orthonormalFrameProperties_holds⟩

end MonopoleEquations
