import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RangeComplementSpanning

section
variable {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

theorem forall_exists_add_sum_iff_range_sup_span_eq_top (D : X →ₗ[ℝ] Y) {n : ℕ} (w : Fin n → Y) :
    (∀ y, ∃ (v : X) (c : RealCoordinateSpace n), y = D v + ∑ j, c j • w j) ↔
      LinearMap.range D ⊔ Submodule.span ℝ (Set.range w) = ⊤ := by
  constructor
  · intro h
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨v, c, rfl⟩ := h y
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨v, rfl⟩) (Submodule.mem_sup_right
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
  · intro hsp y
    have hy : y ∈ LinearMap.range D ⊔ Submodule.span ℝ (Set.range w) := by
      rw [hsp]; exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨h, rfl⟩ := LinearMap.mem_range.1 ha
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hb
    exact ⟨h, WithLp.toLp 2 c, by simp⟩
end

section
variable {X Y M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup M] [NormedSpace ℝ M]

theorem exists_closed_finiteCodim_le_range_of_prod (D : X →L[ℝ] Y) (δ : X →L[ℝ] M) (hF : IsFiniteIndex (D.prod δ)) :
    ∃ V : Submodule ℝ Y, IsClosed (V : Set Y) ∧ FiniteDimensional ℝ (Y ⧸ V) ∧
      V ≤ LinearMap.range (D : X →ₗ[ℝ] Y) := by
  set R : Submodule ℝ (Y × M) := LinearMap.range ((D.prod δ : X →L[ℝ] Y × M) : X →ₗ[ℝ] Y × M) with hR
  have hRc : IsClosed (R : Set (Y × M)) := hF.isClosed_range
  have : FiniteDimensional ℝ ((Y × M) ⧸ R) := hF.finiteDimensional_cokernel
  refine ⟨R.comap (LinearMap.inl ℝ Y M), ?_, ?_, ?_⟩
  · have : ((R.comap (LinearMap.inl ℝ Y M) : Submodule ℝ Y) : Set Y) = (fun y => (y, (0 : M))) ⁻¹' R := by
      ext y; simp
    rw [this]
    exact hRc.preimage (continuous_id.prodMk continuous_const)
  · refine FiniteDimensional.of_injective ((R.comap (LinearMap.inl ℝ Y M)).mapQ R (LinearMap.inl ℝ Y M) le_rfl) ?_
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H y =>
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
      exact (Submodule.Quotient.mk_eq_zero _).2 hq
  · intro y hy
    obtain ⟨v, hv⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1 hy)
    refine ⟨v, ?_⟩
    have := congrArg Prod.fst hv
    simpa using this

theorem forall_exists_add_sum_of_denseRange (D : X →L[ℝ] Y) (δ : X →L[ℝ] M) (hF : IsFiniteIndex (D.prod δ)) {S : Type} [AddCommGroup S]
    [Module ℝ S] (ι : S →ₗ[ℝ] Y) (hι : DenseRange ι) {n : ℕ} (w : Fin n → Y)
    (h : ∀ s, ∃ (v : X) (c : RealCoordinateSpace n), ι s = D v + ∑ j, c j • w j) :
    ∀ y, ∃ (v : X) (c : RealCoordinateSpace n), y = D v + ∑ j, c j • w j := by
  obtain ⟨V, hVc, hVf, hVle⟩ := exists_closed_finiteCodim_le_range_of_prod D δ hF
  have hsp := forall_exists_add_sum_iff_range_sup_span_eq_top (D : X →ₗ[ℝ] Y) w
  simp only [ContinuousLinearMap.coe_coe] at hsp
  rw [hsp]
  set W := LinearMap.range (D : X →ₗ[ℝ] Y) ⊔ Submodule.span ℝ (Set.range w) with hW
  have hWc : IsClosed (W : Set Y) :=
    Submodule.isClosed_mono_of_finiteDimensional_quotient hVc (hVle.trans le_sup_left)
  have hsub : Set.range ι ⊆ (W : Set Y) := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨v, c, hs⟩ := h s
    rw [hs]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨v, rfl⟩) (Submodule.mem_sup_right
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
  refine eq_top_iff.2 fun y _ => ?_
  have : y ∈ closure (Set.range ι) := by rw [hι.closure_range]; trivial
  exact closure_minimal hsub hWc this
end
end RangeComplementSpanning
end MonopoleEquations
