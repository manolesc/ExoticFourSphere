import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.ManifoldInterior
import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.CriticalPointSecondDerivative
set_option backward.isDefEq.respectTransparency false

open scoped Topology Manifold ContDiff
open Set Function

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W]

lemma writtenInExtChartAt_interior_val_eventuallyEq (x : ManifoldInterior n W) :
    writtenInExtChartAt (𝓡 (n + 1)) (𝓡∂ (n + 1)) x (Subtype.val : ManifoldInterior n W → W)
      =ᶠ[𝓝 (extChartAt (𝓡 (n + 1)) x x)] id := by
  set e := chartAt (EuclideanHalfSpace (n + 1)) x.val with he_def
  have he : e ∈ atlas (EuclideanHalfSpace (n + 1)) W := chart_mem_atlas _ _
  have htarget : (interiorChart e he x).target ∈ 𝓝 (extChartAt (𝓡 (n + 1)) x x) := by
    refine (interiorChart e he x).open_target.mem_nhds ?_
    have : extChartAt (𝓡 (n + 1)) x x = interiorChart e he x x := by
      simp [extChartAt, chartAt_manifoldInterior, he_def]
    rw [this]
    exact (interiorChart e he x).map_source (by simp [he_def])
  filter_upwards [htarget] with u hu
  rw [interiorChart_target] at hu
  have hu' : (𝓡∂ (n + 1)).symm u ∈ e.target ∧ 0 < u 0 := hu
  simp only [writtenInExtChartAt, id_eq, comp_apply]
  have h1 : (extChartAt (𝓡 (n + 1)) x).symm u = (interiorChart e he x).symm u := by
    simp [extChartAt, chartAt_manifoldInterior, he_def]
  rw [h1]
  have h2 : extChartAt (𝓡∂ (n + 1)) (x : W) = e.extend (𝓡∂ (n + 1)) := rfl
  rw [h2, extend_val_interiorChart_symm_apply hu']
  simp only [comp_apply, OpenPartialHomeomorph.coe_trans, e.right_inv hu'.1]
  exact (𝓡∂ (n + 1)).right_inv (by
    rw [range_modelWithCornersEuclideanHalfSpace]; exact hu'.2.le)

theorem hasMFDerivAt_interior_val (x : ManifoldInterior n W) :
    HasMFDerivAt (𝓡 (n + 1)) (𝓡∂ (n + 1)) (Subtype.val : ManifoldInterior n W → W) x
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have h := ((hasFDerivAt_id (𝕜 := ℝ) (extChartAt (𝓡 (n + 1)) x x)).congr_of_eventuallyEq
    (writtenInExtChartAt_interior_val_eventuallyEq x)).hasFDerivWithinAt (s := range (𝓡 (n + 1)))
  exact h

theorem mdifferentiableAt_interior_val (x : ManifoldInterior n W) :
    MDifferentiableAt (𝓡 (n + 1)) (𝓡∂ (n + 1)) (Subtype.val : ManifoldInterior n W → W) x :=
  (hasMFDerivAt_interior_val x).mdifferentiableAt

theorem mfderiv_comp_interior_val {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : W → F}
    (x : ManifoldInterior n W) (hg : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, F) g x.val) :
    mfderiv (𝓡 (n + 1)) 𝓘(ℝ, F) (g ∘ Subtype.val) x = mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, F) g x.val := by
  rw [mfderiv_comp x hg (mdifferentiableAt_interior_val x), (hasMFDerivAt_interior_val x).mfderiv]
  exact ContinuousLinearMap.comp_id _

theorem isCriticalPoint_comp_interior_val_iff {g : W → ℝ} (x : ManifoldInterior n W)
    (hg : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) g x.val) :
    ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.IsCriticalPoint (𝓡 (n + 1)) (g ∘ Subtype.val) x ↔
      mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) g x.val = 0 := by
  rw [ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.IsCriticalPoint, mfderiv_comp_interior_val x hg]

theorem contMDiff_comp_interior_val {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : W → F}
    {k : ℕ∞} (hg : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, F) k g) :
    ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, F) k (g ∘ (Subtype.val : ManifoldInterior n W → W)) :=
  hg.comp (contMDiff_interior_val.of_le (by exact_mod_cast (le_top : k ≤ ⊤)))

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar
