import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.InteriorInclusionDeriv

open scoped Topology Manifold ContDiff
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

lemma val_extChartAt_symm_eventuallyEq (x : ManifoldInterior n W) :
    (fun u => ((extChartAt (𝓡 (n + 1)) x).symm u : W)) =ᶠ[𝓝 (extChartAt (𝓡 (n + 1)) x x)]
      fun u => (extChartAt (𝓡∂ (n + 1)) (x : W)).symm u := by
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
  have h1 : (extChartAt (𝓡 (n + 1)) x).symm u = (interiorChart e he x).symm u := by
    simp [extChartAt, chartAt_manifoldInterior, he_def]
  rw [h1, interiorChart_symm_apply hu']
  rfl

lemma extChartAt_interiorVal_apply (x : ManifoldInterior n W) :
    extChartAt (𝓡∂ (n + 1)) (x : W) x = extChartAt (𝓡 (n + 1)) x x := by
  simp [extChartAt, chartAt_manifoldInterior]

theorem contMDiffAt_iff_comp_interiorVal {g : W → F'} {k : ℕ∞} (x : ManifoldInterior n W) :
    ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ, F') k g x ↔
      ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ, F') k (g ∘ Subtype.val) x := by
  constructor
  · intro hg
    exact hg.comp x ((contMDiff_interior_val x).of_le (by exact_mod_cast (le_top : k ≤ ⊤)))
  · intro hg
    rw [contMDiffAt_iff] at hg ⊢
    refine ⟨((isOpenEmbedding_interior_val (n := n) (W := W)).continuousAt_iff (x := x)).1 hg.1, ?_⟩
    have h2 := hg.2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp,
      ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ] at h2 ⊢
    have h3 : ContDiffAt ℝ k (g ∘ fun u => (extChartAt (𝓡∂ (n + 1)) (x : W)).symm u)
        (extChartAt (𝓡 (n + 1)) x x) :=
      h2.congr_of_eventuallyEq (by
        filter_upwards [val_extChartAt_symm_eventuallyEq x] with u hu
        simp only [comp_apply, hu])
    rw [extChartAt_interiorVal_apply]
    exact h3.contDiffWithinAt

theorem contMDiff_of_comp_interiorVal_of_eventuallyEq {f g : W → F'} {k : ℕ∞}
    (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, F') k f)
    (hfg : g =ᶠ[𝓝ˢ ((𝓡∂ (n + 1)).boundary W)] f)
    (hg : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, F') k (g ∘ (Subtype.val : ManifoldInterior n W → W))) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, F') k g := by
  intro y
  by_cases hy : y ∈ (𝓡∂ (n + 1)).interior W
  · exact (contMDiffAt_iff_comp_interiorVal ⟨y, hy⟩).2 (hg ⟨y, hy⟩)
  · have hyb : y ∈ (𝓡∂ (n + 1)).boundary W := by
      rw [← ModelWithCorners.compl_interior]; exact hy
    have : g =ᶠ[𝓝 y] f := (eventually_nhdsSet_iff_forall.1 hfg) y hyb
    exact (hf y).congr_of_eventuallyEq this

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar
