import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.CellAttachmentCompactPreimage
set_option backward.isDefEq.respectTransparency false

open scoped Topology Manifold ContDiff
open Set Function Filter Metric

noncomputable section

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

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] hf honly hK in
lemma descendingCell_subset_sublevelSet : D.descendingCellSet ⊆ sublevelSet f (f p + ε) := fun x hx => by
  have h1 : D.modifiedFunction x ≤ f p - ε := D.union_descendingCell_subset_sublevelSet_modifiedFunction (Or.inr hx)
  have h2 : x ∈ sublevelSet D.modifiedFunction (f p + ε) := by
    rw [mem_sublevelSet]; linarith [D.size_pos]
  exact D.sublevelSet_modifiedFunction_add_eq.le h2

theorem exists_deformationRetraction_onto_cellUnion :
    ∃ Hd : C(unitInterval × ↥(sublevelSet f (f p + ε)), M),
      (∀ x, Hd (0, x) = x.1) ∧
      (∀ t x, f (Hd (t, x)) ≤ f p + ε) ∧
      (∀ x, Hd (1, x) ∈ sublevelSet f (f p - ε) ∪ D.descendingCellSet) ∧
      (∀ t x, x.1 ∈ sublevelSet f (f p - ε) ∪ D.descendingCellSet → Hd (t, x) = x.1) := by
  obtain ⟨Φ⟩ := D.nonempty_transverseFlow_modifiedFunction_of_isCompact hf honly hK
  have hFs := D.contMDiff_modifiedFunction hf
  have hab : f p - ε ≤ f p + ε := by linarith [D.size_pos]
  have hj : ∀ x : ↥(sublevelSet f (f p + ε)), (x : M) ∈ sublevelSet D.modifiedFunction (f p + ε) := fun x => by
    rw [D.sublevelSet_modifiedFunction_add_eq]; exact x.2
  let j : C(↥(sublevelSet f (f p + ε)), ↥(sublevelSet D.modifiedFunction (f p + ε))) :=
    ⟨fun x => ⟨x, hj x⟩, continuous_subtype_val.subtype_mk hj⟩
  let H₁ := Φ.retractionHomotopy hFs hab
  let r₁ := Φ.sublevelSetRetraction hFs hab
  let H₂ := D.cellUnionDeformationHomotopy
  let H₂' : ContinuousMap.Homotopy ((sublevelSetInclusion hab).comp ((ContinuousMap.id _).comp r₁))
      ((sublevelSetInclusion hab).comp ((D.cellUnionInclusion.comp D.cellUnionRetraction).comp r₁)) :=
    (ContinuousMap.Homotopy.refl (sublevelSetInclusion hab)).comp (H₂.compContinuousMap r₁)
  let Htot := H₁.trans H₂'
  refine ⟨⟨fun q => (Htot (q.1, j q.2) : M), continuous_subtype_val.comp
    (Htot.continuous.comp (continuous_fst.prodMk (j.continuous.comp continuous_snd)))⟩,
    fun x => ?_, fun t x => ?_, fun x => ?_, fun t x hx => ?_⟩
  · change (Htot (0, j x) : M) = x
    rw [Htot.apply_zero]; rfl
  · change f (Htot (t, j x) : M) ≤ f p + ε
    have h2 : (Htot (t, j x) : M) ∈ sublevelSet D.modifiedFunction (f p + ε) := (Htot (t, j x)).2
    have h3 : sublevelSet D.modifiedFunction (f p + ε) ⊆ sublevelSet f (f p + ε) := D.sublevelSet_modifiedFunction_add_eq.le
    exact h3 h2
  · change (Htot (1, j x) : M) ∈ _
    rw [Htot.apply_one]
    exact (D.cellUnionRetraction (r₁ (j x))).2
  · change (Htot (t, j x) : M) = x
    have hFx : (x : M) ∈ sublevelSet D.modifiedFunction (f p - ε) := D.union_descendingCell_subset_sublevelSet_modifiedFunction hx
    have hjx : j x = sublevelSetInclusion hab ⟨(x : M), hFx⟩ := Subtype.ext (by rfl)
    have hr₁ : r₁ (j x) = ⟨x, hFx⟩ := by rw [hjx]; exact Φ.sublevelSetRetraction_sublevelSetInclusion hFs hab _
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs with h
    · exact Φ.retractionHomotopy_apply_of_le hFs hab _ (j x) hFx
    · change ((sublevelSetInclusion hab) (H₂ (_, r₁ (j x))) : M) = x
      rw [hr₁]
      exact D.cellUnionDeformationHomotopy_apply_of_mem _ ⟨x, hFx⟩ hx

end CriticalPassageData

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {f : M → ℝ} {p : M}

theorem exists_cell_attachment_deformation_of_isCompact (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hp : IsCriticalPoint I f p) (hH : IsNondegenerate (secondDeriv I f p)) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      IsCompact (f ⁻¹' Icc (f p - ε) (f p + ε)) →
      (∀ x, IsCriticalPoint I f x → f x ∈ Icc (f p - ε) (f p + ε) → x = p) →
      ∃ e : Set M, IsClosed e ∧ e ⊆ sublevelSet f (f p + ε) ∧
        (∃ χ : ↥e ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (negativeIndex (secondDeriv I f p)))) 1,
          ∀ x : ↥e, (x : M) ∈ sublevelSet f (f p - ε) ↔
            ((χ x : closedBall (0 : EuclideanSpace ℝ (Fin (negativeIndex (secondDeriv I f p)))) 1) :
              EuclideanSpace ℝ (Fin (negativeIndex (secondDeriv I f p)))) ∈
              sphere (0 : EuclideanSpace ℝ (Fin (negativeIndex (secondDeriv I f p)))) 1) ∧
        ∃ Hd : C(unitInterval × ↥(sublevelSet f (f p + ε)), M),
          (∀ x, Hd (0, x) = x.1) ∧ (∀ t x, f (Hd (t, x)) ≤ f p + ε) ∧
          (∀ x, Hd (1, x) ∈ sublevelSet f (f p - ε) ∪ e) ∧
          (∀ t x, x.1 ∈ sublevelSet f (f p - ε) ∪ e → Hd (t, x) = x.1) := by
  obtain ⟨ε₀, hε₀, hD⟩ := CriticalPassageData.exists_pos_forall_nonempty hf hp hH
  refine ⟨ε₀, hε₀, fun ε hε hle hK honly => ?_⟩
  obtain ⟨D⟩ := hD ε hε hle
  rw [← D.index_eq]
  exact ⟨D.descendingCellSet, D.isClosed_descendingCell, D.descendingCell_subset_sublevelSet, ⟨D.descendingCellHomeomorphClosedBall, D.mem_sublevelSet_iff_norm_eq_one⟩,
    D.exists_deformationRetraction_onto_cellUnion hf honly hK⟩

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory
