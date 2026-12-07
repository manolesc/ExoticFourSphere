import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.SphereLocalHomologyGenerator
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.OrientationFrameSign
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology

variable (l : ℕ)

def chartInvEmbedding (x₀ : Sphere l) : (EuclideanSpace ℝ (Fin (l + 1))) → (EuclideanSpace ℝ (Fin (l + 1 + 1))) :=
  Subtype.val ∘ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).symm

lemma contDiff_chartInvEmbedding (x₀ : Sphere l) : ContDiff ℝ 1 (chartInvEmbedding l x₀) := by
  have h1 : ContMDiffOn (𝓡 (l + 1)) (𝓡 (l + 1 + 1)) 1 (chartInvEmbedding l x₀) (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).target :=
    ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (l + 1 + 1))) (n := l + 1)).of_le le_top).comp_contMDiffOn
      (contMDiffOn_chart_symm (I := 𝓡 (l + 1)) (n := 1) (x := x₀))
  have ht : (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).target = univ := stereographic'_target (-x₀)
  rw [ht] at h1
  exact contDiffOn_univ.1 (contMDiffOn_iff_contDiffOn.1 h1)

def chartMatrix (x₀ u : Sphere l) : Matrix (Fin (l + 1 + 1)) (Fin (l + 1 + 1)) ℝ :=
  Matrix.of fun a b => (Matrix.vecCons (u : EuclideanSpace ℝ (Fin (l + 1 + 1)))
    (fun i => fderiv ℝ (chartInvEmbedding l x₀) (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀ u) (EuclideanSpace.single i 1)) b) a

lemma continuousOn_chartMatrix (x₀ : Sphere l) :
    ContinuousOn (chartMatrix l x₀) (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source := by
  refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => ?_
  refine Fin.cases ?_ (fun i => ?_) b
  · simp only [chartMatrix, Matrix.of_apply, Matrix.cons_val_zero]
    exact ((PiLp.continuous_apply 2 (fun _ : Fin (l + 1 + 1) => ℝ) a).comp continuous_subtype_val).continuousOn
  · simp only [chartMatrix, Matrix.of_apply, Matrix.cons_val_succ]
    have hf : Continuous fun v => fderiv ℝ (chartInvEmbedding l x₀) v := (contDiff_chartInvEmbedding l x₀).continuous_fderiv one_ne_zero
    have h1 : ContinuousOn (fun u => fderiv ℝ (chartInvEmbedding l x₀) (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀ u) (EuclideanSpace.single i 1))
        (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source :=
      ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1)).continuous.comp hf).comp_continuousOn
        (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).continuousOn
    exact (PiLp.continuous_apply 2 (fun _ : Fin (l + 1 + 1) => ℝ) a).comp_continuousOn h1

lemma continuousOn_det_chartMatrix (x₀ : Sphere l) :
    ContinuousOn (fun u => (chartMatrix l x₀ u).det) (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source :=
  (continuous_id.matrix_det : Continuous fun A : Matrix (Fin (l + 1 + 1)) (Fin (l + 1 + 1)) ℝ => A.det).comp_continuousOn
    (continuousOn_chartMatrix l x₀)

section

variable {l}
variable (x₀ : Sphere l) {u : Sphere l} (hu : u ∈ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source)

def chartDerivEquiv : TangentSpace (𝓡 (l + 1)) u ≃L[ℝ] TangentSpace (𝓡 (l + 1)) (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀ u) :=
  (mdifferentiable_chart (I := 𝓡 (l + 1)) x₀).mfderiv hu

def chartFrameBasis : Module.Basis (Fin (l + 1)) ℝ (TangentSpace (𝓡 (l + 1)) u) :=
  (EuclideanSpace.basisFun (Fin (l + 1)) ℝ).toBasis.map (chartDerivEquiv x₀ hu).symm.toLinearEquiv

lemma chartFrameBasis_apply (i : Fin (l + 1)) :
    chartFrameBasis x₀ hu i = mfderiv (𝓡 (l + 1)) (𝓡 (l + 1)) (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).symm
      (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀ u) (EuclideanSpace.single i 1) := by
  simp [chartFrameBasis, chartDerivEquiv, OpenPartialHomeomorph.MDifferentiable.mfderiv]

lemma transverseFrame_chartFrameBasis :
    transverseFrame Subtype.val (sphereOutwardNormal (l + 1)) u (chartFrameBasis x₀ hu) =
      fun b => (WithLp.toLp 2 fun a => chartMatrix l x₀ u a b : EuclideanSpace ℝ (Fin (l + 1 + 1))) := by
  funext b
  refine Fin.cases ?_ (fun i => ?_) b
  · change (u : EuclideanSpace ℝ (Fin (l + 1 + 1))) = WithLp.toLp 2 (fun a => chartMatrix l x₀ u a 0)
    ext a; simp [chartMatrix]
  · simp only [transverseFrame, Matrix.cons_val_succ, chartFrameBasis_apply]
    have hsymm : MDifferentiableAt (𝓡 (l + 1)) (𝓡 (l + 1)) (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).symm
        (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀ u) :=
      (mdifferentiable_chart (I := 𝓡 (l + 1)) x₀).mdifferentiableAt_symm ((chartAt _ x₀).map_source hu)
    have hval : MDifferentiableAt (𝓡 (l + 1)) (𝓡 (l + 1 + 1)) (Subtype.val : Sphere l → EuclideanSpace ℝ (Fin (l + 1 + 1)))
        ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).symm (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀ u)) :=
      ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (l + 1 + 1))) (n := l + 1)).of_le le_top).mdifferentiableAt one_ne_zero
    have hcomp := mfderiv_comp (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀ u) hval hsymm
    have happ := DFunLike.congr_fun hcomp
      (EuclideanSpace.single i 1 : TangentSpace (𝓡 (l + 1)) (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀ u))
    have happ' : (mfderiv (𝓡 (l + 1)) (𝓡 (l + 1 + 1)) (Subtype.val : Sphere l → EuclideanSpace ℝ (Fin (l + 1 + 1)))
        ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).symm (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀ u)))
        ((mfderiv (𝓡 (l + 1)) (𝓡 (l + 1)) (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).symm
          (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀ u)) (EuclideanSpace.single i 1)) =
        (mfderiv (𝓡 (l + 1)) (𝓡 (l + 1 + 1)) (Subtype.val ∘ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).symm)
          (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀ u)) (EuclideanSpace.single i 1) := happ.symm
    rw [(chartAt _ x₀).left_inv hu] at happ'
    refine happ'.trans ?_
    change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1 + 1))) (chartInvEmbedding l x₀) _ _ = _
    rw [mfderiv_eq_fderiv]
    change (fderiv ℝ (chartInvEmbedding l x₀) _ _ : EuclideanSpace ℝ (Fin (l + 1 + 1))) = _
    ext a; simp [chartMatrix]

end

section

variable {l}
variable (x₀ : Sphere l) {u : Sphere l} (hu : u ∈ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source)

lemma modelTangentBasis_det_transverseFrame :
    (modelTangentBasis (l + 1 + 1) (u : EuclideanSpace ℝ (Fin (l + 1 + 1)))).det
        (transverseFrame Subtype.val (sphereOutwardNormal (l + 1)) u (chartFrameBasis x₀ hu)) =
      (chartMatrix l x₀ u).det := by
  rw [transverseFrame_chartFrameBasis, Module.Basis.det_apply]
  congr 1

theorem basisSign_chartFrameBasis :
    basisSign (chartFrameBasis x₀ hu) ((standardSphereOrientation (l + 1)).toFun u) = realSign (chartMatrix l x₀ u).det := by
  rw [basisSign_standardSphereOrientation,
    frameSign_eq_frameSign _ (modelTangentBasis (l + 1 + 1) (u : EuclideanSpace ℝ (Fin (l + 1 + 1)))), frameSign,
    modelTangentBasis_det_transverseFrame]
  unfold basisSign; rw [if_pos rfl, one_mul]

include hu in
theorem det_chartMatrix_ne_zero : (chartMatrix l x₀ u).det ≠ 0 := by
  rw [← modelTangentBasis_det_transverseFrame x₀ hu]
  exact (det_ne_zero_iff_det_ne_zero _ _ _).1
    (det_transverseFrame_ne_zero_of_tangentBasis Subtype.val (sphereOutwardNormal (l + 1)) (det_transverseFrame_sphereOutwardNormal_ne_zero (l + 1) u) (chartFrameBasis x₀ hu))

theorem realSign_det_chartMatrix_eq_of_mem_source {u u' : Sphere l} (hu : u ∈ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source)
    (hu' : u' ∈ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source) :
    realSign (chartMatrix l x₀ u).det = realSign (chartMatrix l x₀ u').det := by
  have hsrc : (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source = ({-x₀}ᶜ : Set (Sphere l)) := stereographic'_source (-x₀)
  have hconn : IsPreconnected (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source := by
    rw [hsrc]
    have := instContractibleSpaceComplSingleton l (-x₀)
    exact isPreconnected_iff_preconnectedSpace.2 (inferInstance : PreconnectedSpace ↥({-x₀}ᶜ : Set (Sphere l)))
  by_contra hne
  have hcont := continuousOn_det_chartMatrix l x₀
  have h0 : (0 : ℝ) ∈ (fun v => (chartMatrix l x₀ v).det) '' (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source := by
    have hd := det_chartMatrix_ne_zero x₀ hu
    have hd' := det_chartMatrix_ne_zero x₀ hu'
    rcases lt_or_gt_of_ne hd with h1 | h1 <;> rcases lt_or_gt_of_ne hd' with h2 | h2
    · exact absurd (by rw [realSign_of_neg h1, realSign_of_neg h2]) hne
    · exact hconn.intermediate_value hu hu' hcont ⟨h1.le, h2.le⟩
    · exact hconn.intermediate_value hu' hu hcont ⟨h2.le, h1.le⟩
    · exact absurd (by rw [realSign_of_pos h1, realSign_of_pos h2]) hne
  obtain ⟨v, hv, hv0⟩ := h0
  exact det_chartMatrix_ne_zero x₀ hv hv0

theorem basisSign_chartFrameBasis_eq_of_mem_source {u u' : Sphere l} (hu : u ∈ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source)
    (hu' : u' ∈ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source) :
    basisSign (chartFrameBasis x₀ hu) ((standardSphereOrientation (l + 1)).toFun u) =
      basisSign (chartFrameBasis x₀ hu') ((standardSphereOrientation (l + 1)).toFun u') := by
  rw [basisSign_chartFrameBasis, basisSign_chartFrameBasis, realSign_det_chartMatrix_eq_of_mem_source x₀ hu hu']

end

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology
