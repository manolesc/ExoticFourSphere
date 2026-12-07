import MonopoleEquations.ThickenedFiniteIndexSystems.LiftedChartCover
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RegularPerturbationExistence
open ParametrizedGaugeSystem MeasureTheory

theorem finite_image_of_isCompact_of_locally_constant {α β : Type} [TopologicalSpace α] (K : Set α) (hK : IsCompact K) (h : α → β)
    (hloc : ∀ k ∈ K, ∃ U ∈ 𝓝 k, ∀ k' ∈ U, k' ∈ K → h k' = h k) : (h '' K).Finite := by
  choose U hU hc using hloc
  obtain ⟨T, hT⟩ := hK.elim_nhds_subcover' U hU
  refine (T.finite_toSet.image fun k => h k.1).subset ?_
  rintro _ ⟨k, hk, rfl⟩
  have := hT hk
  simp only [mem_iUnion] at this
  obtain ⟨j, hjT, hkj⟩ := this
  exact ⟨j, hjT, (hc j.1 j.2 k hkj hk).symm⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

theorem contDiffAt_and_hasFDerivAt_snd_fibre (V : Set (ℝ × RealCoordinateSpace N)) (ψ : ℝ × RealCoordinateSpace N → E × RealCoordinateSpace N) (hV : IsOpen V) (hψ : ContDiffOn ℝ ∞ ψ V)
    (t : ℝ) (u : RealCoordinateSpace N) (hu : (t, u) ∈ V) :
    ContDiffAt ℝ ∞ (fun u' => (ψ (t, u')).2) u ∧
    HasFDerivAt (fun u' => (ψ (t, u')).2) (ContinuousLinearMap.snd ℝ E (RealCoordinateSpace N) ∘L fibreFderiv ψ (t, u)) u := by
  have h1 : ContDiffAt ℝ ∞ (fun u' => ψ (t, u')) u :=
    (hψ.contDiffAt (hV.mem_nhds hu)).comp u (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨contDiffAt_snd.comp u h1, ?_⟩
  have h2 : HasFDerivAt (fun u' => ψ (t, u')) (fibreFderiv ψ (t, u)) u :=
    (h1.differentiableAt (by simp)).hasFDerivAt
  exact (ContinuousLinearMap.snd ℝ E (RealCoordinateSpace N)).hasFDerivAt.comp u h2

theorem exists_small_regular_value_of_finite_charts {ι : Type} [Fintype ι] (V : ι → Set (ℝ × RealCoordinateSpace N)) (ψ : ι → ℝ × RealCoordinateSpace N → E × RealCoordinateSpace N)
    (hV : ∀ j, IsOpen (V j)) (hψ : ∀ j, ContDiffOn ℝ ∞ (ψ j) (V j)) (t ρ : ℝ) (hρ : 0 < ρ) :
    ∃ l : RealCoordinateSpace N, ‖l‖ < ρ ∧ ∀ j u, (t, u) ∈ V j → (ψ j (t, u)).2 = l →
      (ContinuousLinearMap.snd ℝ E (RealCoordinateSpace N) ∘L fibreFderiv (ψ j) (t, u)).det ≠ 0 := by
  have hnull : ∀ j, volume ((fun u' => (ψ j (t, u')).2) ''
      {u | (t, u) ∈ V j ∧ (ContinuousLinearMap.snd ℝ E (RealCoordinateSpace N) ∘L fibreFderiv (ψ j) (t, u)).det = 0}) = 0 := by
    intro j
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun u => ContinuousLinearMap.snd ℝ E (RealCoordinateSpace N) ∘L fibreFderiv (ψ j) (t, u)) ?_ ?_
    · intro u hu
      exact (contDiffAt_and_hasFDerivAt_snd_fibre (V j) (ψ j) (hV j) (hψ j) t u hu.1).2.hasFDerivWithinAt
    · intro u hu; exact hu.2
  have hU := measure_iUnion_null hnull
  by_contra hcon
  push_neg at hcon
  have hsub : Metric.ball (0 : RealCoordinateSpace N) ρ ⊆ ⋃ j, (fun u' => (ψ j (t, u')).2) ''
      {u | (t, u) ∈ V j ∧ (ContinuousLinearMap.snd ℝ E (RealCoordinateSpace N) ∘L fibreFderiv (ψ j) (t, u)).det = 0} := by
    intro l hl
    rw [mem_ball_zero_iff] at hl
    obtain ⟨j, u, hu, hul, hdet⟩ := hcon l hl
    exact mem_iUnion.2 ⟨j, u, ⟨hu, hdet⟩, hul⟩
  exact (Metric.measure_ball_pos volume (0 : RealCoordinateSpace N) hρ).ne' (measure_mono_null hsub hU)

theorem exists_injOn_of_det_ne_zero (f : RealCoordinateSpace N → RealCoordinateSpace N) (u : RealCoordinateSpace N) (hf : ContDiffAt ℝ ∞ f u) (f' : RealCoordinateSpace N →L[ℝ] RealCoordinateSpace N)
    (hf' : HasFDerivAt f f' u) (hdet : f'.det ≠ 0) : ∃ U, IsOpen U ∧ u ∈ U ∧ InjOn f U := by
  have hs : HasStrictFDerivAt f f' u := by
    have := hf.hasStrictFDerivAt (by simp)
    rwa [hf'.fderiv] at this
  set e := f'.toContinuousLinearEquivOfDetNeZero hdet
  have hs' : HasStrictFDerivAt f (e : RealCoordinateSpace N →L[ℝ] RealCoordinateSpace N) u := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]; exact hs
  refine ⟨(hs'.toOpenPartialHomeomorph f).source, (hs'.toOpenPartialHomeomorph f).open_source,
    hs'.mem_toOpenPartialHomeomorph_source, ?_⟩
  have := (hs'.toOpenPartialHomeomorph f).injOn
  rwa [HasStrictFDerivAt.toOpenPartialHomeomorph_coe] at this
end

end RegularPerturbationExistence
end MonopoleEquations
