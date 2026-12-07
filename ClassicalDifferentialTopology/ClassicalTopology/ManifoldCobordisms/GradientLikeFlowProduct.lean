import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.BoundaryComponentDiffeomorph
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.IntervalSmoothness
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.ProductStructureOfFlow

open scoped Manifold ContDiff Topology
open Set Function
open Fact.Manifold

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.IccSmoothness

universe u
variable {n : ℕ} {C : ManifoldTriad.{u} n} {f : C.total → ℝ}

variable (C f) in
structure GradientLikeFlow where
  flow : C.total × ℝ → C.total
  trajectoryStart : C.total → C.total
  contMDiffOn_flow : ContMDiffOn ((modelWithCornersEuclideanHalfSpace (n + 1)).prod 𝓘(ℝ, ℝ))
    (modelWithCornersEuclideanHalfSpace (n + 1)) ∞ flow (range C.incomingInclusion ×ˢ (Icc (0 : ℝ) 1 : Set ℝ))
  f_flow : ∀ w ∈ range C.incomingInclusion, ∀ t ∈ (Icc (0 : ℝ) 1 : Set ℝ), f (flow (w, t)) = t
  flow_zero : ∀ w ∈ range C.incomingInclusion, flow (w, 0) = w
  contMDiff_trajectoryStart : ContMDiff (modelWithCornersEuclideanHalfSpace (n + 1))
    (modelWithCornersEuclideanHalfSpace (n + 1)) ∞ trajectoryStart
  trajectoryStart_mem_range : ∀ w, trajectoryStart w ∈ range C.incomingInclusion
  flow_trajectoryStart : ∀ w, flow (trajectoryStart w, f w) = w
  trajectoryStart_flow : ∀ w ∈ range C.incomingInclusion, ∀ t ∈ (Icc (0 : ℝ) 1 : Set ℝ), trajectoryStart (flow (w, t)) = w

namespace GradientLikeFlow

variable (D : GradientLikeFlow C f) (h01 : ∀ w, f w ∈ (Icc (0 : ℝ) 1 : Set ℝ))

def trajectoryStartInBoundary (w : C.total) : C.incomingBoundaryOpens :=
  ⟨⟨D.trajectoryStart w, C.range_incomingInclusion_subset_boundary (D.trajectoryStart_mem_range w)⟩, (C.mem_incomingBoundaryOpens_iff _).2 (D.trajectoryStart_mem_range w)⟩

@[simp] lemma coe_trajectoryStartInBoundary (w : C.total) : ((D.trajectoryStartInBoundary w : ManifoldBoundary n C.total) : C.total) = D.trajectoryStart w := rfl

lemma contMDiff_trajectoryStartInBoundary :
    ContMDiff (modelWithCornersEuclideanHalfSpace (n + 1)) (𝓡 n) ∞ D.trajectoryStartInBoundary :=
  ContMDiff.codRestrict_opens _ (ContMDiff.codRestrict_boundary _ D.contMDiff_trajectoryStart)

def toProd (w : C.total) : C.bottom × (Icc (0 : ℝ) 1 : Set ℝ) :=
  (C.incomingDiffeomorph.symm (D.trajectoryStartInBoundary w), ⟨f w, h01 w⟩)

def ofProd (p : C.bottom × (Icc (0 : ℝ) 1 : Set ℝ)) : C.total := D.flow (C.incomingInclusion p.1, (p.2 : ℝ))

lemma incomingInclusion_incomingDiffeomorph_symm (u : C.incomingBoundaryOpens) :
    C.incomingInclusion (C.incomingDiffeomorph.symm u) = ((u : ManifoldBoundary n C.total) : C.total) := by
  rw [← incomingDiffeomorph_coe, Diffeomorph.apply_symm_apply]

lemma incomingDiffeomorph_symm_eq (v : C.bottom) (u : C.incomingBoundaryOpens) (hu : ((u : ManifoldBoundary n C.total) : C.total) = C.incomingInclusion v) :
    C.incomingDiffeomorph.symm u = v := by
  have : u = C.incomingDiffeomorph v := Subtype.ext (Subtype.ext (by rw [hu, incomingDiffeomorph_coe]))
  rw [this, Diffeomorph.symm_apply_apply]

lemma ofProd_toProd (w : C.total) : D.ofProd (D.toProd h01 w) = w := by
  simp only [ofProd, toProd, incomingInclusion_incomingDiffeomorph_symm, coe_trajectoryStartInBoundary]
  exact D.flow_trajectoryStart w

lemma toProd_ofProd (p : C.bottom × (Icc (0 : ℝ) 1 : Set ℝ)) : D.toProd h01 (D.ofProd p) = p := by
  obtain ⟨v, t⟩ := p
  have hfoot : D.trajectoryStart (D.flow (C.incomingInclusion v, (t : ℝ))) = C.incomingInclusion v := D.trajectoryStart_flow _ ⟨v, rfl⟩ _ t.prop
  refine Prod.ext ?_ (Subtype.ext ?_)
  · exact incomingDiffeomorph_symm_eq v _ (by rw [coe_trajectoryStartInBoundary]; exact hfoot)
  · exact D.f_flow _ ⟨v, rfl⟩ _ t.prop

lemma contMDiff_toProd (hf : ContMDiff (modelWithCornersEuclideanHalfSpace (n + 1)) 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff (modelWithCornersEuclideanHalfSpace (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞
      (D.toProd h01) := by
  rw [contMDiff_prod_Icc_iff]
  exact ⟨C.incomingDiffeomorph.symm.contMDiff.comp D.contMDiff_trajectoryStartInBoundary, hf⟩

lemma contMDiff_ofProd :
    ContMDiff ((𝓡 n).prod (𝓡∂ 1)) (modelWithCornersEuclideanHalfSpace (n + 1)) ∞ D.ofProd := by
  have hg : ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, ℝ)) (modelWithCornersEuclideanHalfSpace (n + 1)) ∞
      (fun p : C.bottom × ℝ => D.flow (C.incomingInclusion p.1, p.2))
      (univ ×ˢ (Icc (0 : ℝ) 1 : Set ℝ)) :=
    D.contMDiffOn_flow.comp (C.contMDiff_incomingInclusion.prodMap contMDiff_id).contMDiffOn
      fun p hp => ⟨⟨p.1, rfl⟩, hp.2⟩
  exact hg.contMDiff_restrict_Icc

def prodDiffeomorph (hf : ContMDiff (modelWithCornersEuclideanHalfSpace (n + 1)) 𝓘(ℝ, ℝ) ∞ f) :
    C.total ≃ₘ⟮𝓡∂ (n + 1), (𝓡 n).prod (𝓡∂ 1)⟯ (C.bottom × (Icc (0 : ℝ) 1 : Set ℝ)) where
  toFun := D.toProd h01
  invFun := D.ofProd
  left_inv := D.ofProd_toProd h01
  right_inv := D.toProd_ofProd h01
  contMDiff_toFun := D.contMDiff_toProd h01 hf
  contMDiff_invFun := D.contMDiff_ofProd

@[simp] lemma prodDiffeomorph_apply_snd
    (hf : ContMDiff (modelWithCornersEuclideanHalfSpace (n + 1)) 𝓘(ℝ, ℝ) ∞ f) (w : C.total) :
    ((D.prodDiffeomorph h01 hf w).2 : ℝ) = f w := rfl

lemma prodDiffeomorph_symm_apply
    (hf : ContMDiff (modelWithCornersEuclideanHalfSpace (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (p : C.bottom × (Icc (0 : ℝ) 1 : Set ℝ)) :
    (D.prodDiffeomorph h01 hf).symm p = D.flow (C.incomingInclusion p.1, (p.2 : ℝ)) := rfl

end GradientLikeFlow

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

end
