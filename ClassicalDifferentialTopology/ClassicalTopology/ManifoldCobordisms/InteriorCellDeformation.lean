import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.InteriorInclusionDeriv
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.Basic
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.CellAttachmentDeformationRetraction

open scoped Topology Manifold ContDiff
open Set Function Filter Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]

instance instSecondCountableTopologyManifoldInterior [SigmaCompactSpace W] :
    SecondCountableTopology (ManifoldInterior n W) := by
  haveI : SecondCountableTopology (EuclideanHalfSpace (n + 1)) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  haveI : SecondCountableTopology W :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (n + 1)) W
  infer_instance

instance instLocallyCompactSpaceManifoldInterior
    [IsManifold (𝓡∂ (n + 1)) ∞ W] : LocallyCompactSpace (ManifoldInterior n W) :=
  ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (n + 1))) (ManifoldInterior n W)

instance instSigmaCompactSpaceManifoldInterior
    [SigmaCompactSpace W] [IsManifold (𝓡∂ (n + 1)) ∞ W] :
    SigmaCompactSpace (ManifoldInterior n W) := inferInstance

theorem isCompact_preimage_comp_interior_val_Icc [CompactSpace W] [IsManifold (𝓡∂ (n + 1)) ∞ W]
    {f : W → ℝ} (hf : Continuous f)
    (hbd : ∀ x ∈ (𝓡∂ (n + 1)).boundary W, f x = 0 ∨ f x = 1) {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    IsCompact ((f ∘ (Subtype.val : ManifoldInterior n W → W)) ⁻¹' Icc a b) := by
  have hK : IsCompact (f ⁻¹' Icc a b) := (isClosed_Icc.preimage hf).isCompact
  have hKi : f ⁻¹' Icc a b ⊆ (𝓡∂ (n + 1)).interior W := by
    intro x hx
    rw [← ModelWithCorners.compl_boundary]
    intro hb'
    rcases hbd x hb' with h | h <;> rw [mem_preimage, h] at hx
    · exact absurd hx.1 (not_le.2 ha)
    · exact absurd hx.2 (not_le.2 hb)
  rw [preimage_comp, isOpenEmbedding_interior_val.isInducing.isCompact_iff,
    image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hKi]
  exact hK

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

universe u

variable {n : ℕ} (C : ManifoldTriad.{u} n)

theorem exists_cell_deformation_of_interior_isCriticalPoint {f : C.total → ℝ}
    (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hbd : ∀ x ∈ (𝓡∂ (n + 1)).boundary C.total, f x = 0 ∨ f x = 1) {p : ManifoldInterior n C.total}
    (hp : IsCriticalPoint (𝓡 (n + 1)) (f ∘ Subtype.val) p)
    (hH : IsNondegenerate (secondDeriv (𝓡 (n + 1)) (f ∘ Subtype.val) p))
    (hc0 : 0 < f p) (hc1 : f p < 1) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      (∀ x : ManifoldInterior n C.total, IsCriticalPoint (𝓡 (n + 1)) (f ∘ Subtype.val) x →
        f x ∈ Icc (f p - ε) (f p + ε) → x = p) →
      ∃ e : Set (ManifoldInterior n C.total), IsClosed e ∧ e ⊆ sublevelSet (f ∘ Subtype.val) (f p + ε) ∧
        (∃ χ : ↥e ≃ₜ closedBall (0 : EuclideanSpace ℝ
            (Fin (negativeIndex (secondDeriv (𝓡 (n + 1)) (f ∘ Subtype.val) p)))) 1,
          ∀ x : ↥e, (x : ManifoldInterior n C.total) ∈ sublevelSet (f ∘ Subtype.val) (f p - ε) ↔
            ((χ x : closedBall (0 : EuclideanSpace ℝ
              (Fin (negativeIndex (secondDeriv (𝓡 (n + 1)) (f ∘ Subtype.val) p)))) 1) :
              EuclideanSpace ℝ (Fin (negativeIndex (secondDeriv (𝓡 (n + 1)) (f ∘ Subtype.val) p)))) ∈
              sphere (0 : EuclideanSpace ℝ
                (Fin (negativeIndex (secondDeriv (𝓡 (n + 1)) (f ∘ Subtype.val) p)))) 1) ∧
        ∃ Hd : C(unitInterval × ↥(sublevelSet (f ∘ Subtype.val) (f p + ε)), ManifoldInterior n C.total),
          (∀ x, Hd (0, x) = x.1) ∧ (∀ t x, f (Hd (t, x)) ≤ f p + ε) ∧
          (∀ x, Hd (1, x) ∈ sublevelSet (f ∘ Subtype.val) (f p - ε) ∪ e) ∧
          (∀ t x, x.1 ∈ sublevelSet (f ∘ Subtype.val) (f p - ε) ∪ e → Hd (t, x) = x.1) := by
  obtain ⟨ε₀, hε₀, h⟩ :=
    exists_cell_attachment_deformation_of_isCompact (contMDiff_comp_interior_val hf) hp hH
  refine ⟨min ε₀ (min (f p) (1 - f p) / 2), lt_min hε₀ (by
    have := lt_min hc0 (by linarith : 0 < 1 - f p); linarith), fun ε hε hle honly => ?_⟩
  have hle₀ : ε ≤ ε₀ := hle.trans (min_le_left _ _)
  have hε' : ε ≤ min (f p) (1 - f p) / 2 := hle.trans (min_le_right _ _)
  have hK := isCompact_preimage_comp_interior_val_Icc (W := C.total) hf.continuous hbd
    (a := f p - ε) (b := f p + ε)
    (by have := min_le_left (f p) (1 - f p); linarith)
    (by have := min_le_right (f p) (1 - f p); linarith)
  exact h ε hε hle₀ hK honly

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
