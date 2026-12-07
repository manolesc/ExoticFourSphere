import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.CrossingTimeSmoothness

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace GradientSlabData

variable (S : GradientSlabData I M)

def chartFlowHeightSubLevel (x₀ : M) (w : (E × ℝ) × ℝ) : ℝ := S.chartFlowHeight x₀ (w.1.1, w.2) - w.1.2

lemma chartFlowHeightSubLevel_apply (x₀ : M) (w : (E × ℝ) × ℝ) :
    S.chartFlowHeightSubLevel x₀ w = S.heightFunction (S.cutoffFlow w.2 ((extChartAt I x₀).symm w.1.1)) - w.1.2 := rfl

lemma contDiffAt_chartFlowHeightSubLevel (x₀ : M) (c₀ t₀ : ℝ) :
    ContDiffAt ℝ ∞ (S.chartFlowHeightSubLevel x₀) ((extChartAt I x₀ x₀, c₀), t₀) := by
  have h1 : ContDiffAt ℝ ∞ (fun w : (E × ℝ) × ℝ => (w.1.1, w.2)) ((extChartAt I x₀ x₀, c₀), t₀) :=
    (contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd
  have h2 : ContDiffAt ℝ ∞ (S.chartFlowHeight x₀ ∘ fun w : (E × ℝ) × ℝ => (w.1.1, w.2))
      ((extChartAt I x₀ x₀, c₀), t₀) :=
    ContDiffAt.comp ((extChartAt I x₀ x₀, c₀), t₀) (S.contDiffAt_chartFlowHeight x₀ t₀) h1
  exact h2.sub (contDiffAt_snd.comp _ contDiffAt_fst)

lemma fderiv_chartFlowHeightSubLevel_comp_inr (x₀ : M) (c₀ t₀ : ℝ) :
    fderiv ℝ (S.chartFlowHeightSubLevel x₀) ((extChartAt I x₀ x₀, c₀), t₀) ∘L ContinuousLinearMap.inr ℝ (E × ℝ) ℝ =
      (1 : ℝ →L[ℝ] ℝ).smulRight (S.derivAlongCutoffField (S.cutoffFlow t₀ x₀)) := by
  have h1 : HasFDerivAt (fun t : ℝ => S.chartFlowHeightSubLevel x₀ ((extChartAt I x₀ x₀, c₀), t))
      (fderiv ℝ (S.chartFlowHeightSubLevel x₀) ((extChartAt I x₀ x₀, c₀), t₀) ∘L ContinuousLinearMap.inr ℝ (E × ℝ) ℝ) t₀ :=
    ((S.contDiffAt_chartFlowHeightSubLevel x₀ c₀ t₀).differentiableAt (by simp)).hasFDerivAt.comp t₀
      (hasFDerivAt_prodMk_right _ _)
  have h2 : HasFDerivAt (fun t : ℝ => S.chartFlowHeightSubLevel x₀ ((extChartAt I x₀ x₀, c₀), t))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (S.derivAlongCutoffField (S.cutoffFlow t₀ x₀))) t₀ := by
    have : (fun t : ℝ => S.chartFlowHeightSubLevel x₀ ((extChartAt I x₀ x₀, c₀), t)) = fun t => S.heightFunction (S.cutoffFlow t x₀) - c₀ := by
      ext t; rw [chartFlowHeightSubLevel, S.chartFlowHeight_self]
    rw [this]
    exact ((S.hasDerivAt_heightFunction_flow x₀ t₀).sub_const c₀).hasFDerivAt.congr_fderiv (by ext; simp)
  exact h1.unique h2

variable {S} {a b : ℝ}

theorem contMDiffAt_uncurry_crossingTime (hreg : ∀ c ∈ Ioo a b, S.RegularInteriorLevel c) {c₀ : ℝ} (hc₀ : c₀ ∈ Ioo a b)
    {x₀ : M} (hx₀ : x₀ ∈ S.orbitsMeetingLevel c₀) :
    ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : M × ℝ => S.crossingTime p.2 p.1) (x₀, c₀) := by
  set ch := extChartAt I x₀ with hch
  set t₀ := S.crossingTime c₀ x₀
  have hf : ContDiffAt ℝ ∞ (S.chartFlowHeightSubLevel x₀) ((ch x₀, c₀), t₀) := S.contDiffAt_chartFlowHeightSubLevel x₀ c₀ t₀
  have hfu : S.chartFlowHeightSubLevel x₀ ((ch x₀, c₀), t₀) = 0 := by
    rw [chartFlowHeightSubLevel, hch, S.chartFlowHeight_self]; simp only; rw [heightFunction_flow_crossingTime hx₀, sub_self]
  have hσ : 0 < S.derivAlongCutoffField (S.cutoffFlow t₀ x₀) := (hreg c₀ hc₀).derivAlongCutoffField_pos (heightFunction_flow_crossingTime hx₀)
  have hinv : (fderiv ℝ (S.chartFlowHeightSubLevel x₀) ((ch x₀, c₀), t₀) ∘L
      ContinuousLinearMap.inr ℝ (E × ℝ) ℝ).IsInvertible := by
    rw [hch, S.fderiv_chartFlowHeightSubLevel_comp_inr]; exact isInvertible_smulRight_one hσ.ne'
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set ψ : E × ℝ → ℝ := hf.implicitFunction hn hinv
  have hψ : ContDiffAt ℝ ∞ ψ (ch x₀, c₀) := hf.contDiffAt_implicitFunction hn hinv
  have hev : ∀ᶠ w in 𝓝 (ch x₀, c₀), S.chartFlowHeightSubLevel x₀ (w, ψ w) = 0 := by
    have := hf.eventually_apply_implicitFunction hn hinv
    rw [hfu] at this
    exact this
  have hcont : ContinuousAt (fun p : M × ℝ => (ch p.1, p.2)) (x₀, c₀) :=
    ((continuousAt_extChartAt (I := I) x₀).comp continuousAt_fst).prodMk continuousAt_snd
  have heq : (fun p : M × ℝ => S.crossingTime p.2 p.1) =ᶠ[𝓝 (x₀, c₀)] fun p => ψ (ch p.1, p.2) := by
    have h2 : ∀ᶠ p : M × ℝ in 𝓝 (x₀, c₀), S.chartFlowHeightSubLevel x₀ ((ch p.1, p.2), ψ (ch p.1, p.2)) = 0 :=
      hcont.eventually hev
    have h3 : ∀ᶠ p : M × ℝ in 𝓝 (x₀, c₀), p.1 ∈ ch.source :=
      continuousAt_fst.eventually (extChartAt_source_mem_nhds (I := I) x₀)
    have h4 : ∀ᶠ p : M × ℝ in 𝓝 (x₀, c₀), p.2 ∈ Ioo a b :=
      continuousAt_snd.eventually (Ioo_mem_nhds hc₀.1 hc₀.2)
    filter_upwards [h2, h3, h4] with p hp hps hpc
    rw [chartFlowHeightSubLevel_apply, ← hch, ch.left_inv hps, sub_eq_zero] at hp
    exact (hreg p.2 hpc).crossingTime_eq_of_heightFunction_flow_eq hp
  have hrhs : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : M × ℝ => ψ (ch p.1, p.2)) (x₀, c₀) := by
    have hψ' : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ ψ (ch x₀, c₀) := by
      have h0 : ContMDiffAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℝ) ∞ ψ (ch x₀, c₀) := hψ.contMDiffAt
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h0
      exact h0
    have hch' : ContMDiffAt I 𝓘(ℝ, E) ∞ ch x₀ := contMDiffAt_extChartAt
    have hinner : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : M × ℝ => (ch p.1, p.2)) (x₀, c₀) :=
      (hch'.comp (x₀, c₀) contMDiffAt_fst).prodMk contMDiffAt_snd
    exact hψ'.comp (x₀, c₀) hinner
  exact hrhs.congr_of_eventuallyEq heq

theorem contMDiffAt_flow_crossingTime (hreg : ∀ c ∈ Ioo a b, S.RegularInteriorLevel c) {c₀ : ℝ} (hc₀ : c₀ ∈ Ioo a b)
    {x₀ : M} (hx₀ : x₀ ∈ S.orbitsMeetingLevel c₀) :
    ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : M × ℝ => S.cutoffFlow (S.crossingTime p.2 p.1) p.1) (x₀, c₀) :=
  (S.contMDiff_uncurry_flow (S.crossingTime c₀ x₀, x₀)).comp (f := fun p : M × ℝ => (S.crossingTime p.2 p.1, p.1)) (x₀, c₀)
    ((contMDiffAt_uncurry_crossingTime hreg hc₀ hx₀).prodMk contMDiffAt_fst)

end GradientSlabData

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
