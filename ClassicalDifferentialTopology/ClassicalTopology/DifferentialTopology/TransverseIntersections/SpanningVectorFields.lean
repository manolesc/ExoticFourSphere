import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

open scoped Manifold Topology ContDiff Bundle
open Set Filter Function Bundle

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_vectorField_eventuallyEq (x₀ : M) (v : E) :
    ∃ X : (x : M) → TangentSpace I x, CMDiff ∞ (T% X) ∧
      ∀ᶠ x in 𝓝 x₀, X x = (trivializationAt E (TangentSpace I) x₀).symm x v := by
  set e := trivializationAt E (TangentSpace I) x₀
  have hbase : e.baseSet = (chartAt H x₀).source := TangentBundle.trivializationAt_baseSet x₀
  let Y : (x : M) → TangentSpace I x := fun x => e.symm x v
  have hY : CMDiff[e.baseSet] ∞ (T% Y) := by
    rw [e.contMDiffOn_section_baseSet_iff]
    refine (contMDiffOn_const (c := v)).congr fun x hx => ?_
    simp only [Y, e.apply_mk_symm hx v]
  obtain ⟨ρ⟩ : Nonempty (SmoothBumpFunction I x₀) := inferInstance
  refine ⟨fun x => ρ x • Y x, ?_, ?_⟩
  · exact ρ.contMDiff.contMDiffOn.smul_section_of_tsupport (chartAt H x₀).open_source
      ρ.tsupport_subset_chartAt_source (hbase ▸ hY)
  · filter_upwards [ρ.eventuallyEq_one] with x hx
    simp [hx, Y]

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem span_range_trivialization_symm_basis {ι : Type*} (b : Module.Basis ι ℝ E)
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e] {x : M} (hx : x ∈ e.baseSet) :
    Submodule.span ℝ (Set.range fun j => e.symm x (b j)) = ⊤ := by
  have hlin : (fun j => e.symm x (b j)) = ⇑(e.symmL ℝ x).toLinearMap ∘ ⇑b := by
    funext j; simp [e.symmL_apply hx]
  rw [hlin, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, LinearMap.range_eq_top]
  intro w
  exact ⟨(e ⟨x, w⟩).2, by simp [e.symmL_apply hx, e.symm_apply_apply_mk hx]⟩

variable [CompactSpace M]

variable (I M) in
theorem exists_fin_vectorFields_span :
    ∃ (N : ℕ) (X : Fin N → (x : M) → TangentSpace I x),
      (∀ i, CMDiff ∞ (T% (X i))) ∧ ∀ x, Submodule.span ℝ (Set.range fun i => X i x) = ⊤ := by
  classical
  set d := Module.finrank ℝ E
  let b : Module.Basis (Fin d) ℝ E := Module.finBasis ℝ E
  have hloc : ∀ (x₀ : M) (j : Fin d), ∃ X : (x : M) → TangentSpace I x, CMDiff ∞ (T% X) ∧
      ∀ᶠ x in 𝓝 x₀, X x = (trivializationAt E (TangentSpace I) x₀).symm x (b j) :=
    fun x₀ j => exists_vectorField_eventuallyEq x₀ (b j)
  choose Y hYs hYeq using hloc
  let U : M → Set M := fun x₀ =>
    {x | x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet ∧ ∀ j, Y x₀ j x = (trivializationAt E (TangentSpace I) x₀).symm x (b j)}
  have hU : ∀ x₀, U x₀ ∈ 𝓝 x₀ := fun x₀ => by
    have h1 : (trivializationAt E (TangentSpace I) x₀).baseSet ∈ 𝓝 x₀ :=
      (trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)
    have h2 : ∀ᶠ x in 𝓝 x₀, ∀ j, Y x₀ j x = (trivializationAt E (TangentSpace I) x₀).symm x (b j) :=
      eventually_all.2 fun j => hYeq x₀ j
    exact inter_mem h1 h2
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U hU
  let ι := ↥t × Fin d
  let eqv : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => Y (eqv.symm i).1 (eqv.symm i).2, fun i => hYs _ _, fun x => ?_⟩
  have hx : x ∈ ⋃ x₀ ∈ t, U x₀ := by rw [ht]; exact mem_univ x
  obtain ⟨x₀, hx₀t, hxU⟩ := mem_iUnion₂.1 hx
  refine eq_top_iff.2 ((span_range_trivialization_symm_basis b (trivializationAt E (TangentSpace I) x₀) hxU.1).symm.le.trans
    (Submodule.span_mono ?_))
  rintro _ ⟨j, rfl⟩
  exact ⟨eqv (⟨x₀, hx₀t⟩, j), by simpa only [Equiv.symm_apply_apply] using hxU.2 j⟩

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology
