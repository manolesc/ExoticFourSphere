import MonopoleEquations.QuotientGluingModel.TubeAtlas
import FourManifoldQuotient.TubeShearCutoffs.VerticalTubeChart

open scoped Topology ContDiff Manifold
open Set Metric Complex Filter FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.VerticalTubeChart
open FourManifoldQuotient.VerticalTubeChart MonopoleEquations.BubbleGluing

def verticalNormalCoord (k : Parameters) (p : ComplexTwoSpace) : ComplexTwoSpace := (p.1 / ((radialFactor k p.2 : ℝ) : ℂ), p.2)

def verticalNormalCoordInv (k : Parameters) (q : ComplexTwoSpace) : ComplexTwoSpace := (q.1 * ((radialFactor k q.2 : ℝ) : ℂ), q.2)

section
variable (hB : BasicCutoffProperties) (k : Parameters) (hc : 0 < k.cutoffRadius) (hc4 : k.cutoffRadius < 1 / 4)
include hB hc hc4

theorem verticalTubeRadius_ne_zero (f : ℂ) (hf : f ≠ 1) : ((radialFactor k f : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (verticalTubeRadius_pos hB k hc hc4 f hf).ne'

theorem verticalNormalCoordInv_verticalNormalCoord (p : ComplexTwoSpace) (hp : p.2 ≠ 1) : verticalNormalCoordInv k (verticalNormalCoord k p) = p :=
  Prod.ext (div_mul_cancel₀ _ (verticalTubeRadius_ne_zero hB k hc hc4 p.2 hp)) rfl

theorem verticalNormalCoord_verticalNormalCoordInv (q : ComplexTwoSpace) (hq : q.2 ≠ 1) : verticalNormalCoord k (verticalNormalCoordInv k q) = q :=
  Prod.ext (mul_div_cancel_right₀ _ (verticalTubeRadius_ne_zero hB k hc hc4 q.2 hq)) rfl

theorem contDiffAt_verticalNormalCoord (p : ComplexTwoSpace) (hp : p.2 ≠ 1) : ContDiffAt ℝ ∞ (verticalNormalCoord k) p :=
  (contDiffAt_complex_div contDiffAt_fst (contDiffAt_verticalTubeRadius_comp hB k hc hc4 contDiffAt_snd hp) (verticalTubeRadius_ne_zero hB k hc hc4 _ hp)).prodMk
    contDiffAt_snd

theorem contDiffAt_verticalNormalCoordInv (q : ComplexTwoSpace) (hq : q.2 ≠ 1) : ContDiffAt ℝ ∞ (verticalNormalCoordInv k) q :=
  (contDiffAt_fst.mul (contDiffAt_verticalTubeRadius_comp hB k hc hc4 contDiffAt_snd hq)).prodMk contDiffAt_snd

theorem norm_verticalNormalCoord_fst (p : ComplexTwoSpace) (hp : p.2 ≠ 1) : ‖(verticalNormalCoord k p).1‖ = relativeNormalSize k .vertical p * Real.exp k.neckLength := by
  have hr := verticalTubeRadius_pos hB k hc hc4 p.2 hp
  have hs : 0 < Real.sqrt (k.interpolatedNorm p.2) := Real.sqrt_pos.mpr (hB.interpolatedNorm_pos k p.2 hc hc4 hp)
  have he := Real.exp_pos k.neckLength
  show ‖p.1 / ((radialFactor k p.2 : ℝ) : ℂ)‖ = ‖p.1‖ / Real.sqrt (k.interpolatedNorm p.2) * Real.exp k.neckLength
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
  unfold radialFactor
  rw [Real.exp_neg]
  field_simp

theorem isOpen_verticalTubeDomain : IsOpen (verticalTubeDomain k) := by
  have hL := hB.continuous_interpolatedNorm k hc hc4
  show IsOpen ({p : ComplexTwoSpace | p.1 ≠ 0} ∩ ({p : ComplexTwoSpace | ‖p.1‖ < tubeRadius k * Real.sqrt (k.interpolatedNorm p.2)} ∩
    ({p : ComplexTwoSpace | p.2 ≠ 0} ∩ {p : ComplexTwoSpace | p.2 ≠ 1})))
  exact (isOpen_ne_fun continuous_fst continuous_const).inter
    ((isOpen_lt (by fun_prop) (continuous_const.mul (Real.continuous_sqrt.comp (hL.comp continuous_snd)))).inter
    ((isOpen_ne_fun continuous_snd continuous_const).inter (isOpen_ne_fun continuous_snd continuous_const)))

variable (hV : VerticalTubeEqRescaledChart)
include hV

theorem verticalTubeChart_eq_verticalTube (p : ComplexTwoSpace) (hp : p.2 ≠ 1) : verticalTubeChart k p = k.verticalTube (verticalNormalCoord k p) := (hV k hc hc4 p hp).1

theorem mem_verticalTubeDomain_iff (p : ComplexTwoSpace) (hp : p.2 ≠ 1) : p ∈ verticalTubeDomain k ↔ verticalNormalCoord k p ∈ TubeFace.chartDomain .vertical := (hV k hc hc4 p hp).2

theorem isSmoothLocalDiffeomorphAt_verticalTubeChart (hC : LocalDiffeomorphCriteria) (hT : ∀ q ∈ TubeFace.chartDomain .vertical, IsSmoothLocalDiffeomorphAt k.verticalTube q) (p : ComplexTwoSpace)
    (hp : p ∈ verticalTubeDomain k) : IsSmoothLocalDiffeomorphAt (verticalTubeChart k) p := by
  have hp1 : p.2 ≠ 1 := hp.2.2.2
  have hq : verticalNormalCoord k p ∈ TubeFace.chartDomain .vertical := (mem_verticalTubeDomain_iff hB k hc hc4 hV p hp1).1 hp
  have hf : IsLocalDiffeomorphAt modelComplexTwoSpace modelComplexTwoSpace ∞ k.verticalTube (verticalNormalCoord k p) := hT _ hq
  refine hC.2.1 (verticalTubeChart k) (fun w => verticalNormalCoordInv k (hf.localInverse w)) p ?_ ?_
  · have hPc : ContinuousAt (verticalNormalCoord k) p := (contDiffAt_verticalNormalCoord hB k hc hc4 p hp1).continuousAt
    have hleft : ∀ᶠ v in 𝓝 p, (hf.localInverse ∘ k.verticalTube) (verticalNormalCoord k v) = id (verticalNormalCoord k v) :=
      hPc.tendsto.eventually hf.localInverse_eventuallyEq_left
    filter_upwards [(isOpen_verticalTubeDomain hB k hc hc4).mem_nhds hp, hleft] with v hv hv2
    have hv1 : v.2 ≠ 1 := hv.2.2.2
    refine ⟨?_, ?_⟩
    · have hqv := (mem_verticalTubeDomain_iff hB k hc hc4 hV v hv1).1 hv
      have hfv : IsLocalDiffeomorphAt modelComplexTwoSpace modelComplexTwoSpace ∞ k.verticalTube (verticalNormalCoord k v) := hT _ hqv
      have h15 : ContDiffAt ℝ ∞ k.verticalTube (verticalNormalCoord k v) := contMDiffAt_iff_contDiffAt.mp hfv.contMDiffAt
      have hcomp : ContDiffAt ℝ ∞ (k.verticalTube ∘ verticalNormalCoord k) v := h15.comp v (contDiffAt_verticalNormalCoord hB k hc hc4 v hv1)
      apply hcomp.congr_of_eventuallyEq
      have hO : IsOpen {q : ComplexTwoSpace | q.2 ≠ 1} := isOpen_ne_fun continuous_snd continuous_const
      filter_upwards [hO.mem_nhds hv1] with q hq1
      exact verticalTubeChart_eq_verticalTube hB k hc hc4 hV q hq1
    · have h2 : hf.localInverse (k.verticalTube (verticalNormalCoord k v)) = verticalNormalCoord k v := hv2
      show verticalNormalCoordInv k (hf.localInverse (verticalTubeChart k v)) = v
      rw [verticalTubeChart_eq_verticalTube hB k hc hc4 hV v hv1, h2]
      exact verticalNormalCoordInv_verticalNormalCoord hB k hc hc4 v hv1
  · rw [verticalTubeChart_eq_verticalTube hB k hc hc4 hV p hp1]
    have hsrc := hf.localInverse_open_source.mem_nhds hf.localInverse_mem_source
    have hLc : ContinuousAt hf.localInverse (k.verticalTube (verticalNormalCoord k p)) :=
      hf.localInverse_contMDiffAt.continuousAt
    have hL0 : hf.localInverse (k.verticalTube (verticalNormalCoord k p)) = verticalNormalCoord k p :=
      hf.localInverse_left_inv hf.localInverse_mem_target
    have hne : ∀ᶠ w in 𝓝 (k.verticalTube (verticalNormalCoord k p)), (hf.localInverse w).2 ≠ 1 := by
      have hc2 : ContinuousAt (fun w => (hf.localInverse w).2) (k.verticalTube (verticalNormalCoord k p)) :=
        continuous_snd.continuousAt.comp hLc
      exact hc2.eventually_ne (by rw [hL0]; exact hp1)
    filter_upwards [hsrc, hne] with w hw hw1
    have hLw : ContDiffAt ℝ ∞ hf.localInverse w := contMDiffAt_iff_contDiffAt.mp
      (hf.localInverse_contMDiffOn.contMDiffAt (hf.localInverse_open_source.mem_nhds hw))
    exact (contDiffAt_verticalNormalCoordInv hB k hc hc4 _ hw1).comp w hLw

end
end MonopoleEquations.VerticalTubeChart

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.VerticalTubeChart

theorem verticalTubeIsChart [Fact VerticalTubeEqRescaledChart] [Fact BasicCutoffProperties] [Fact VerticalTubeLocation] [Fact VerticalTubeInjectiveLocalDiffeomorph] [Fact LocalDiffeomorphCriteria] :
    VerticalTubeIsChart := by
  have hV : VerticalTubeEqRescaledChart := Fact.out
  have hB : BasicCutoffProperties := Fact.out
  have hLV : VerticalTubeLocation := Fact.out
  have hT : VerticalTubeInjectiveLocalDiffeomorph := Fact.out
  have hC : LocalDiffeomorphCriteria := Fact.out
  filter_upwards [hB.eventually_isSmall (1 / 4) (by norm_num), hLV 1 one_pos, hT] with k hk hkL hkT
  obtain ⟨hc, hc4, -, -⟩ := hk
  have e1 : ∀ p ∈ verticalTubeDomain k, verticalTubeChart k p = k.verticalTube (verticalNormalCoord k p) := fun p hp =>
    verticalTubeChart_eq_verticalTube hB k hc hc4 hV p hp.2.2.2
  have e2 : ∀ p ∈ verticalTubeDomain k, verticalNormalCoord k p ∈ TubeFace.chartDomain .vertical := fun p hp =>
    (mem_verticalTubeDomain_iff hB k hc hc4 hV p hp.2.2.2).1 hp
  refine ⟨isOpen_verticalTubeDomain hB k hc hc4, ?_, ?_, ?_⟩
  · intro p hp
    rw [e1 p hp]
    exact (hkL _ (e2 p hp)).1
  · intro p hp p' hp' he
    rw [e1 p hp, e1 p' hp'] at he
    have h := hkT.1 (e2 p hp) (e2 p' hp') he
    calc p = verticalNormalCoordInv k (verticalNormalCoord k p) := (verticalNormalCoordInv_verticalNormalCoord hB k hc hc4 p hp.2.2.2).symm
      _ = verticalNormalCoordInv k (verticalNormalCoord k p') := by rw [h]
      _ = p' := verticalNormalCoordInv_verticalNormalCoord hB k hc hc4 p' hp'.2.2.2
  · intro p hp
    exact isSmoothLocalDiffeomorphAt_verticalTubeChart hB k hc hc4 hV hC hkT.2 p hp

instance instFactVerticalTubeIsChart
    [Fact VerticalTubeEqRescaledChart] [Fact BasicCutoffProperties] [Fact VerticalTubeLocation] [Fact VerticalTubeInjectiveLocalDiffeomorph] [Fact LocalDiffeomorphCriteria] : Fact VerticalTubeIsChart :=
  ⟨verticalTubeIsChart⟩

theorem smallVerticalTubesClosed [Fact VerticalTubeEqRescaledChart] [Fact BasicCutoffProperties] [Fact EventuallyVerticalTubeImageClosed] : SmallVerticalTubesClosed := by
  have hV : VerticalTubeEqRescaledChart := Fact.out
  have hB : BasicCutoffProperties := Fact.out
  have hCl : EventuallyVerticalTubeImageClosed := Fact.out
  filter_upwards [hB.eventually_isSmall (1 / 4) (by norm_num), hCl] with k hk hkC
  obtain ⟨hc, hc4, -, -⟩ := hk
  intro m hm
  rcases le_or_gt m 0 with h0 | h0
  · intro u _ _
    filter_upwards with v
    rintro ⟨p, ⟨hp, hr⟩, -⟩
    have : 0 < relativeNormalSize k .vertical p := div_pos (norm_pos_iff.mpr hp.1)
      (Real.sqrt_pos.mpr (hB.interpolatedNorm_pos k p.2 hc hc4 hp.2.2.2))
    linarith
  · have hexp : Real.exp (Real.log (m * Real.exp k.neckLength)) = m * Real.exp k.neckLength :=
      Real.exp_log (by positivity)
    have hm' : Real.log (m * Real.exp k.neckLength) < tubeRadialLength := by
      rw [← Real.exp_lt_exp, hexp]
      have h1 : m * Real.exp k.neckLength < Real.exp (tubeRadialLength - k.neckLength) * Real.exp k.neckLength :=
        mul_lt_mul_of_pos_right hm (Real.exp_pos _)
      rwa [← Real.exp_add, sub_add_cancel] at h1
    have heq : verticalTubeChart k '' {p | p ∈ verticalTubeDomain k ∧ relativeNormalSize k .vertical p ≤ m} =
        k.verticalTube '' {q | q ∈ TubeFace.chartDomain .vertical ∧ ‖q.1‖ ≤ Real.exp (Real.log (m * Real.exp k.neckLength))} := by
      ext u
      constructor
      · rintro ⟨p, ⟨hp, hr⟩, rfl⟩
        refine ⟨verticalNormalCoord k p, ⟨(mem_verticalTubeDomain_iff hB k hc hc4 hV p hp.2.2.2).1 hp, ?_⟩,
          (verticalTubeChart_eq_verticalTube hB k hc hc4 hV p hp.2.2.2).symm⟩
        rw [norm_verticalNormalCoord_fst hB k hc hc4 p hp.2.2.2, hexp]
        exact mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le
      · rintro ⟨q, ⟨hq, hr⟩, rfl⟩
        have hq1 : q.2 ≠ 1 := hq.2.2.2
        have hP1 : (verticalNormalCoordInv k q).2 ≠ 1 := hq1
        have hPP := verticalNormalCoord_verticalNormalCoordInv hB k hc hc4 q hq1
        refine ⟨verticalNormalCoordInv k q, ⟨(mem_verticalTubeDomain_iff hB k hc hc4 hV _ hP1).2 (by rw [hPP]; exact hq), ?_⟩, ?_⟩
        · have h := norm_verticalNormalCoord_fst hB k hc hc4 (verticalNormalCoordInv k q) hP1
          rw [hPP] at h
          rw [hexp, h] at hr
          exact le_of_mul_le_mul_right hr (Real.exp_pos _)
        · rw [verticalTubeChart_eq_verticalTube hB k hc hc4 hV _ hP1, hPP]
    rw [heq]
    exact hkC _ hm'

instance instFactSmallVerticalTubesClosed
    [Fact VerticalTubeEqRescaledChart] [Fact BasicCutoffProperties] [Fact EventuallyVerticalTubeImageClosed] : Fact SmallVerticalTubesClosed := ⟨smallVerticalTubesClosed⟩

end MonopoleEquations.BubbleGluing
