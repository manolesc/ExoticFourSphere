import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.RegularLevelSets
import Mathlib.Analysis.Calculus.ImplicitContDiff

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

lemma isInvertible_smulRight_one {σ : ℝ} (hσ : σ ≠ 0) :
    ((1 : ℝ →L[ℝ] ℝ).smulRight σ).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := (1 : ℝ →L[ℝ] ℝ).smulRight σ⁻¹) ?_ ?_
  · apply ContinuousLinearMap.ext_ring; simp [hσ]
  · apply ContinuousLinearMap.ext_ring; simp [hσ]

namespace GradientSlabData

variable (S : GradientSlabData I M)

lemma contMDiff_heightFunction_comp_flow :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : M × ℝ => S.heightFunction (S.cutoffFlow p.2 p.1)) :=
  S.contMDiff_heightFunction.comp (S.contMDiff_uncurry_flow.comp (contMDiff_snd.prodMk contMDiff_fst))

def chartFlowHeight (x₀ : M) (v : E × ℝ) : ℝ := S.heightFunction (S.cutoffFlow v.2 ((extChartAt I x₀).symm v.1))

lemma chartFlowHeight_apply (x₀ : M) (v : E × ℝ) :
    S.chartFlowHeight x₀ v = S.heightFunction (S.cutoffFlow v.2 ((extChartAt I x₀).symm v.1)) := rfl

lemma chartFlowHeight_self (x₀ : M) (t : ℝ) : S.chartFlowHeight x₀ (extChartAt I x₀ x₀, t) = S.heightFunction (S.cutoffFlow t x₀) := by
  rw [chartFlowHeight_apply, extChartAt_to_inv]

lemma contDiffAt_chartFlowHeight (x₀ : M) (t₀ : ℝ) :
    ContDiffAt ℝ ∞ (S.chartFlowHeight x₀) (extChartAt I x₀ x₀, t₀) := by
  have hψ : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (extChartAt I x₀).symm id) (extChartAt I x₀ x₀, t₀) :=
    ((contMDiffOn_extChartAt_symm x₀).contMDiffAt (extChartAt_target_mem_nhds x₀)).prodMap
      contMDiffAt_id
  have h : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      ((fun p : M × ℝ => S.heightFunction (S.cutoffFlow p.2 p.1)) ∘ Prod.map (extChartAt I x₀).symm id)
      (extChartAt I x₀ x₀, t₀) :=
    (S.contMDiff_heightFunction_comp_flow (x₀, t₀)).comp_of_eq hψ (by simp)
  have h' : ContMDiffAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℝ) ∞ (S.chartFlowHeight x₀) (extChartAt I x₀ x₀, t₀) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]; exact h
  exact h'.contDiffAt

lemma fderiv_chartFlowHeight_comp_inr (x₀ : M) (t₀ : ℝ) :
    fderiv ℝ (S.chartFlowHeight x₀) (extChartAt I x₀ x₀, t₀) ∘L ContinuousLinearMap.inr ℝ E ℝ =
      (1 : ℝ →L[ℝ] ℝ).smulRight (S.derivAlongCutoffField (S.cutoffFlow t₀ x₀)) := by
  have h1 : HasFDerivAt (fun t : ℝ => S.chartFlowHeight x₀ (extChartAt I x₀ x₀, t))
      (fderiv ℝ (S.chartFlowHeight x₀) (extChartAt I x₀ x₀, t₀) ∘L ContinuousLinearMap.inr ℝ E ℝ) t₀ :=
    ((S.contDiffAt_chartFlowHeight x₀ t₀).differentiableAt (by simp)).hasFDerivAt.comp t₀
      (hasFDerivAt_prodMk_right _ _)
  have h2 : HasFDerivAt (fun t : ℝ => S.chartFlowHeight x₀ (extChartAt I x₀ x₀, t))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (S.derivAlongCutoffField (S.cutoffFlow t₀ x₀))) t₀ := by
    simp only [chartFlowHeight_self]
    exact (S.hasDerivAt_heightFunction_flow x₀ t₀).hasFDerivAt
  exact h1.unique h2

variable {S} {b : ℝ}

theorem RegularInteriorLevel.contMDiffAt_crossingTime (hb : S.RegularInteriorLevel b) {x₀ : M} (hx₀ : x₀ ∈ S.orbitsMeetingLevel b) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (S.crossingTime b) x₀ := by
  set c := extChartAt I x₀ with hc
  set t₀ := S.crossingTime b x₀
  have hf : ContDiffAt ℝ ∞ (S.chartFlowHeight x₀) (c x₀, t₀) := S.contDiffAt_chartFlowHeight x₀ t₀
  have hfu : S.chartFlowHeight x₀ (c x₀, t₀) = b := by rw [hc, chartFlowHeight_self]; exact heightFunction_flow_crossingTime hx₀
  have hσ : 0 < S.derivAlongCutoffField (S.cutoffFlow t₀ x₀) := hb.derivAlongCutoffField_pos (heightFunction_flow_crossingTime hx₀)
  have hinv :
      (fderiv ℝ (S.chartFlowHeight x₀) (c x₀, t₀) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    rw [hc, S.fderiv_chartFlowHeight_comp_inr]; exact isInvertible_smulRight_one hσ.ne'
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set ψ : E → ℝ := hf.implicitFunction hn hinv
  have hψ : ContDiffAt ℝ ∞ ψ (c x₀) := hf.contDiffAt_implicitFunction hn hinv
  have hev : ∀ᶠ v in 𝓝 (c x₀), S.chartFlowHeight x₀ (v, ψ v) = b := by
    have := hf.eventually_apply_implicitFunction hn hinv
    rw [hfu] at this
    exact this
  have heq : S.crossingTime b =ᶠ[𝓝 x₀] ψ ∘ c := by
    have h2 : ∀ᶠ x in 𝓝 x₀, S.chartFlowHeight x₀ (c x, ψ (c x)) = b :=
      (continuousAt_extChartAt (I := I) x₀).eventually hev
    filter_upwards [extChartAt_source_mem_nhds (I := I) x₀, h2] with x hx h
    rw [chartFlowHeight_apply, ← hc, c.left_inv hx] at h
    exact hb.crossingTime_eq_of_heightFunction_flow_eq h
  exact (hψ.comp_contMDiffAt contMDiffAt_extChartAt).congr_of_eventuallyEq heq

theorem RegularInteriorLevel.contMDiffAt_levelProjection (hb : S.RegularInteriorLevel b) {x₀ : M} (hx₀ : x₀ ∈ S.orbitsMeetingLevel b) :
    ContMDiffAt I I ∞ (S.levelProjection b) x₀ := by
  have h : ContMDiffAt I I ∞ ((fun p : ℝ × M => S.cutoffFlow p.1 p.2) ∘ fun x => (S.crossingTime b x, x)) x₀ :=
    (S.contMDiff_uncurry_flow (S.crossingTime b x₀, x₀)).comp (f := fun x => (S.crossingTime b x, x)) x₀
      ((hb.contMDiffAt_crossingTime hx₀).prodMk contMDiffAt_id)
  exact h

theorem RegularInteriorLevel.contMDiffOn_crossingTime (hb : S.RegularInteriorLevel b) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (S.crossingTime b) (S.orbitsMeetingLevel b) :=
  fun _ hx => (hb.contMDiffAt_crossingTime hx).contMDiffWithinAt

theorem RegularInteriorLevel.contMDiffOn_levelProjection (hb : S.RegularInteriorLevel b) :
    ContMDiffOn I I ∞ (S.levelProjection b) (S.orbitsMeetingLevel b) :=
  fun _ hx => (hb.contMDiffAt_levelProjection hx).contMDiffWithinAt

theorem RegularInteriorLevel.continuousOn_crossingTime (hb : S.RegularInteriorLevel b) : ContinuousOn (S.crossingTime b) (S.orbitsMeetingLevel b) :=
  hb.contMDiffOn_crossingTime.continuousOn

theorem RegularInteriorLevel.continuousOn_levelProjection (hb : S.RegularInteriorLevel b) :
    ContinuousOn (S.levelProjection b) (S.orbitsMeetingLevel b) :=
  hb.contMDiffOn_levelProjection.continuousOn

end GradientSlabData

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
