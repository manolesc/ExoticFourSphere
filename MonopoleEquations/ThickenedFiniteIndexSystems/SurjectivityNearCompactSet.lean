import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
open scoped Topology ContDiff
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace SurjectiveThickeningExistence
open ParametrizedGaugeSystem

theorem eventually_surjective_nhds {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (T : E →L[ℝ] F)
    (hT : Function.Surjective T) : ∀ᶠ S : E →L[ℝ] F in 𝓝 T, Function.Surjective S := by
  have hr : (T : E →ₗ[ℝ] F).range = ⊤ := LinearMap.range_eq_top.2 hT
  set R := T.nonlinearRightInverseOfSurjective hr
  have hpos : 0 < R.nnnorm := T.nonlinearRightInverseOfSurjective_nnnorm_pos hr
  set c : NNReal := (R.nnnorm)⁻¹ / 2 with hc_def
  have hc : (0:ℝ) < c := by
    have : (0:NNReal) < c := by positivity
    exact_mod_cast this
  have hcR : (c:ℝ) = (R.nnnorm : ℝ)⁻¹ / 2 := by simp [hc_def]
  filter_upwards [Metric.ball_mem_nhds T hc] with S hS
  have hS' : ‖S - T‖ < c := by simpa [dist_eq_norm] using hS
  have happ : ApproximatesLinearOn S T univ c := by
    intro x _ y _
    have e : S x - S y - T (x - y) = (S - T) (x - y) := by
      rw [ContinuousLinearMap.sub_apply, map_sub, map_sub]
    rw [e]
    exact ((S - T).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hS'.le (norm_nonneg _))
  have hk : (0:ℝ) < (R.nnnorm : ℝ)⁻¹ - c := by
    have : (0:ℝ) < (R.nnnorm : ℝ)⁻¹ := by positivity
    rw [hcR]; linarith
  intro y
  have hy : y ∈ closedBall (S 0) (((R.nnnorm : ℝ)⁻¹ - c) * (‖y‖ / ((R.nnnorm : ℝ)⁻¹ - c))) := by
    rw [mul_div_cancel₀ _ hk.ne', map_zero, mem_closedBall, dist_zero_right]
  obtain ⟨x, -, hx⟩ := happ.surjOn_closedBall_of_nonlinearRightInverse R
    (div_nonneg (norm_nonneg y) hk.le) (subset_univ _) hy
  exact ⟨x, hx⟩

theorem exists_tube_subset_of_isCompact {P Q : Type} [TopologicalSpace P] [NormedAddCommGroup Q] {K : Set P} (hK : IsCompact K)
    {U : Set (P × Q)} (hU : IsOpen U) (h : ∀ k ∈ K, (k, (0:Q)) ∈ U) :
    ∃ V : Set P, ∃ ε : ℝ, 0 < ε ∧ IsOpen V ∧ K ⊆ V ∧ ∀ p ∈ V, ∀ l : Q, ‖l‖ < ε → (p, l) ∈ U := by
  obtain ⟨u, v, hu, hv, hKu, h0v, huv⟩ := generalized_tube_lemma hK isCompact_singleton hU
    (by rintro ⟨k, l⟩ ⟨hk, hl⟩; simp only [mem_singleton_iff] at hl; subst hl; exact h k hk)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  refine ⟨u, ε, hε, hu, hKu, fun p hp l hl => huv ⟨hp, hb ?_⟩⟩
  simpa [mem_ball, dist_zero_right] using hl

theorem differentiableAt_slice_of_contDiffOn {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : ℝ × X → Y} {O : Set (ℝ × X)} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) {t : ℝ} {x : X} (hm : (t, x) ∈ O) :
    DifferentiableAt ℝ (fun x' => f (t, x')) x := by
  have h1 : DifferentiableAt ℝ f (t, x) :=
    (hf.contDiffAt (hO.mem_nhds hm)).differentiableAt (by simp)
  exact h1.comp x ((differentiableAt_const t).prodMk differentiableAt_id)

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G]

theorem trivialThickening_linearizedEquation_zero (𝒢 : ParametrizedGaugeSystem X Y L L' G) {N : ℕ} (σ : Fin N → ℝ → X → Y) (O : Set (ℝ × X))
    (ε t : ℝ) (x : X) (hF : DifferentiableAt ℝ (𝒢.fieldEquation t) x)
    (hσ : ∀ i, DifferentiableAt ℝ (σ i t) x) (h : X) (μ : RealCoordinateSpace N) :
    (𝒢.trivialThickening σ O ε).linearizedEquation t (x, 0) (h, μ) = 𝒢.linearizedEquation t x h - ∑ i, μ i • σ i t x := by
  have hA : HasFDerivAt (fun p : X × RealCoordinateSpace N => 𝒢.fieldEquation t p.1)
      (𝒢.linearizedEquation t x ∘L ContinuousLinearMap.fst ℝ X (RealCoordinateSpace N)) (x, 0) :=
    hF.hasFDerivAt.comp (x, (0 : RealCoordinateSpace N)) (hasFDerivAt_fst)
  have hB : ∀ i ∈ (Finset.univ : Finset (Fin N)), HasFDerivAt (fun p : X × RealCoordinateSpace N => p.2 i • σ i t p.1)
      ((0 : RealCoordinateSpace N) i • (fderiv ℝ (σ i t) x ∘L ContinuousLinearMap.fst ℝ X (RealCoordinateSpace N)) +
        (EuclideanSpace.proj i ∘L ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N)).smulRight (σ i t x)) (x, 0) := by
    intro i _
    have hc : HasFDerivAt (fun p : X × RealCoordinateSpace N => p.2 i)
        (EuclideanSpace.proj i ∘L ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N)) (x, 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (x, (0 : RealCoordinateSpace N)) hasFDerivAt_snd
    exact hc.smul ((hσ i).hasFDerivAt.comp (x, (0 : RealCoordinateSpace N)) hasFDerivAt_fst)
  have hS := hA.sub (HasFDerivAt.sum hB)
  have hS' : HasFDerivAt ((𝒢.trivialThickening σ O ε).fieldEquation t) (𝒢.linearizedEquation t x ∘L ContinuousLinearMap.fst ℝ X (RealCoordinateSpace N) -
      ∑ i, ((0 : RealCoordinateSpace N) i • (fderiv ℝ (σ i t) x ∘L ContinuousLinearMap.fst ℝ X (RealCoordinateSpace N)) +
        (EuclideanSpace.proj i ∘L ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N)).smulRight (σ i t x))) (x, 0) := by
    have hfun : (𝒢.trivialThickening σ O ε).fieldEquation t = (fun p : X × RealCoordinateSpace N => 𝒢.fieldEquation t p.1) -
        ∑ i, fun p : X × RealCoordinateSpace N => p.2 i • σ i t p.1 := by
      funext p; simp [ParametrizedGaugeSystem.trivialThickening]
    rw [hfun]; exact hS
  show fderiv ℝ ((𝒢.trivialThickening σ O ε).fieldEquation t) (x, 0) (h, μ) = _
  rw [hS'.fderiv]
  simp

end SurjectiveThickeningExistence
end MonopoleEquations
