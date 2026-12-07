import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.BoundaryDefiningFunction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.SmoothSection

open scoped Topology Manifold ContDiff Bundle
open Set Function Filter Bundle

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W]

lemma contMDiff_directionalDeriv {β : W → ℝ} (hβ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ β)
    {X : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}
    (hX : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ (n + 1)) W))) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ (fun x => directionalDeriv β x (X x)) :=
  ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp (hβ.contMDiff_tangentMap le_rfl)).comp hX

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] in
lemma directionalDeriv_smul {β : W → ℝ} {x : W} (c : ℝ) (v : TangentSpace (𝓡∂ (n + 1)) x) :
    directionalDeriv β x (c • v) = c * directionalDeriv β x v := by
  unfold directionalDeriv; rw [map_smul]; rfl

variable [T2Space W] [CompactSpace W]

theorem exists_normalizedInwardField :
    ∃ Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x,
      ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
          (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡∂ (n + 1)) W)) ∧
        (∀ z ∈ (𝓡∂ (n + 1)).boundary W, 0 < normalCoord (Y z)) ∧
        ∀ᶠ x in 𝓝ˢ ((𝓡∂ (n + 1)).boundary W), directionalDeriv (boundaryDefiningFunction n) x (Y x) = 1 := by
  set β : W → ℝ := boundaryDefiningFunction n
  set X : (x : W) → TangentSpace (𝓡∂ (n + 1)) x := inwardVectorField n
  let ψ : W → ℝ := fun x => directionalDeriv β x (X x)
  have hψ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ ψ :=
    contMDiff_directionalDeriv contMDiff_boundaryDefiningFunction contMDiff_inwardVectorField
  set U : Set W := ψ ⁻¹' Ioi 0 with hU_def
  have hU : IsOpen U := isOpen_Ioi.preimage hψ.continuous
  have hbdU : (𝓡∂ (n + 1)).boundary W ⊆ U := fun z hz => boundaryDefiningFunction_deriv_inwardVectorField_pos hz
  obtain ⟨g, hg0, hg1, hg01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ (n + 1))
    (n := (⊤ : ℕ∞)) hU.isClosed_compl isClosed_boundary
    (disjoint_compl_left_iff_subset.2 hbdU)
  let c : W → ℝ := fun x => g x / ψ x
  have hc : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ c := by
    intro x
    by_cases hx : x ∈ U
    · exact (g.contMDiff x).div₀ (hψ x) (ne_of_gt hx)
    · have h0 : c =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(mem_nhdsSet_iff_forall.1 hg0) x hx] with y hy
        simp only [c, hy, zero_div]
      exact contMDiffAt_const.congr_of_eventuallyEq h0
  refine ⟨fun x => c x • X x, hc.contMDiffOn (s := univ) |>.smul_section
    contMDiff_inwardVectorField.contMDiffOn |> (contMDiffOn_univ.1 ·), fun z hz => ?_, ?_⟩
  · have hψz : 0 < ψ z := hbdU hz
    have hgz : g z = 1 := hg1.self_of_nhdsSet z hz
    rw [normalCoord_smul]
    exact mul_pos (by simp only [c, hgz, one_div]; exact inv_pos.2 hψz) (normalCoord_inwardVectorField_pos hz)
  · filter_upwards [hg1] with x hx
    have hxU : x ∈ U := by
      by_contra hxU
      have : g x = 0 := hg0.self_of_nhdsSet x hxU
      rw [hx] at this; exact one_ne_zero this
    rw [directionalDeriv_smul]
    simp only [c, hx, one_div]
    exact inv_mul_cancel₀ (ne_of_gt hxU)

variable (n) in
def normalizedInwardField : (x : W) → TangentSpace (𝓡∂ (n + 1)) x :=
  (exists_normalizedInwardField (n := n) (W := W)).choose

lemma contMDiff_normalizedInwardField :
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun x => (⟨x, normalizedInwardField n x⟩ : TangentBundle (𝓡∂ (n + 1)) W)) :=
  (exists_normalizedInwardField (n := n) (W := W)).choose_spec.1

lemma normalCoord_normalizedInwardField_pos {z : W} (hz : z ∈ (𝓡∂ (n + 1)).boundary W) :
    0 < normalCoord (normalizedInwardField n z) :=
  (exists_normalizedInwardField (n := n) (W := W)).choose_spec.2.1 z hz

lemma eventually_directionalDeriv_normalizedInwardField_eq_one :
    ∀ᶠ x in 𝓝ˢ ((𝓡∂ (n + 1)).boundary W),
      directionalDeriv (boundaryDefiningFunction n) x (normalizedInwardField n x) = 1 :=
  (exists_normalizedInwardField (n := n) (W := W)).choose_spec.2.2

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar
