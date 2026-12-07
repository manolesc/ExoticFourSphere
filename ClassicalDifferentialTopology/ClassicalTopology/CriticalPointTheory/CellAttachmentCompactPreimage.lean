import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.CellAttachmentAtCriticalLevel

open scoped Topology Manifold ContDiff
open Set Function Filter Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {f : M → ℝ} {a b : ℝ}

theorem RegularIntervalFlowData.nonempty_of_isCompact_preimage_Icc (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hK : IsCompact (f ⁻¹' Icc a b)) (hcrit : ∀ x, f x ∈ Icc a b → ¬ IsCriticalPoint I f x) :
    Nonempty (RegularIntervalFlowData I f a b) := by
  obtain ⟨X, hX, h1, h01, K', hK', -, hsupp⟩ := exists_vectorField_mfderiv_eq_one hf hK isOpen_univ
    (subset_univ _) (fun x hx => hcrit x hx)
  exact ⟨⟨X, hX, fun x => mfderiv I 𝓘(ℝ, ℝ) f x (X x), fun _ => rfl, h01, h1,
    exists_isMIntegralCurve_of_isCompact_support (hX.of_le (by simp)) hK' hsupp⟩⟩

end ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

open ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

namespace CriticalPassageData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {f : M → ℝ} {p : M} {ε : ℝ} (D : CriticalPassageData I f p ε)
  (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
  (honly : ∀ x, IsCriticalPoint I f x → f x ∈ Icc (f p - ε) (f p + ε) → x = p)
  (hK : IsCompact (f ⁻¹' Icc (f p - ε) (f p + ε)))
include hf honly hK

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [SigmaCompactSpace M] honly in
lemma isCompact_preimage_modifiedFunction_Icc : IsCompact (D.modifiedFunction ⁻¹' Icc (f p - ε) (f p + ε)) := by
  refine (hK.union D.isCompact_ellipsoid).of_isClosed_subset
    (isClosed_Icc.preimage (D.contMDiff_modifiedFunction hf).continuous) fun x hx => ?_
  by_cases hxe : x ∈ D.ellipsoid
  · exact Or.inr hxe
  · left; rwa [mem_preimage, ← D.modifiedFunction_eq_of_not_mem_ellipsoid hxe]

lemma nonempty_transverseFlow_modifiedFunction_of_isCompact : Nonempty (RegularIntervalFlowData I D.modifiedFunction (f p - ε) (f p + ε)) :=
  RegularIntervalFlowData.nonempty_of_isCompact_preimage_Icc (D.contMDiff_modifiedFunction hf) (D.isCompact_preimage_modifiedFunction_Icc hf hK)
    fun _ hx => D.not_isCriticalPoint_modifiedFunction honly hx

end CriticalPassageData

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory
