import FourManifoldQuotient.TubeShearCutoffs.CutoffShearAndTubeProperties

open scoped Topology
open Set Metric Complex Filter

noncomputable section
namespace FourManifoldQuotient
namespace VerticalTubeImageClosedness

theorem eq_of_fst_eq_of_rulingCoordinate_eq {u v : ComplexTwoSpace} (h1 : u.1 = v.1) (hx : u.1 ≠ 0) (hf : rulingCoordinate u = rulingCoordinate v) : u = v := by
  unfold rulingCoordinate at hf
  have h3 : 1 - u.1 * u.2 = 1 - v.1 * v.2 := inv_injective hf
  have h4 : u.1 * u.2 = u.1 * v.2 := by rw [← h1] at h3; linear_combination -h3
  exact Prod.ext h1 (mul_left_cancel₀ hx h4)

theorem verticalTube_fst (k : Parameters) (p : ComplexTwoSpace) :
    (k.verticalTube p).1 = p.1 * ((Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm p.2) : ℝ) : ℂ) := rfl

section
variable (B : BasicCutoffProperties) (k : Parameters) (hc : 0 < k.cutoffRadius) (hc4 : k.cutoffRadius < 1 / 4) (g : ComplexTwoSpace → ℂ)
  (hg : k.IsShearInverse k.tubeShear g)
  (hloc : ∀ p ∈ TubeFace.chartDomain .vertical, k.verticalTube p ∈ genericLocus ∧ ‖(k.verticalTube p).1‖ < 1 / 2 * k.cutoffRadius ^ 2 ∧
    rulingCoordinate (k.verticalTube p) = k.tubeShear (k.verticalTube p).1 p.2)
  (m : ℝ) (hm : m < tubeRadialLength)
include B hc hc4 hg hloc hm

theorem norm_fst_le_of_mem_image_verticalTube (u : ComplexTwoSpace) (hu : u ∈ k.verticalTube '' {p | p ∈ TubeFace.chartDomain .vertical ∧ ‖p.1‖ ≤ Real.exp m}) :
    ‖u.1‖ ≤ 1 / 2 * k.cutoffRadius ^ 2 ∧
      ‖u.1‖ ≤ Real.exp m * (Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm (g (u.1, rulingCoordinate u)))) := by
  obtain ⟨p, ⟨hp, hpm⟩, rfl⟩ := hu
  obtain ⟨_, hx, hF⟩ := hloc p hp
  have hc2 : 0 < k.cutoffRadius ^ 2 := by positivity
  refine ⟨hx.le, ?_⟩
  rw [hF, (hg _ p.2 (by linarith)).1, verticalTube_fst, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right hpm (by positivity)

theorem mem_image_verticalTube_of_norm_fst_le (u : ComplexTwoSpace) (hu : u ∈ genericLocus) (h1 : ‖u.1‖ ≤ 1 / 2 * k.cutoffRadius ^ 2)
    (h2 : ‖u.1‖ ≤ Real.exp m * (Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm (g (u.1, rulingCoordinate u))))) :
    u ∈ k.verticalTube '' {p | p ∈ TubeFace.chartDomain .vertical ∧ ‖p.1‖ ≤ Real.exp m} := by
  obtain ⟨hx0, _, hxs, _⟩ := hu
  have hc2 : 0 < k.cutoffRadius ^ 2 := by positivity
  have hxlt : ‖u.1‖ < k.cutoffRadius ^ 2 := by linarith
  have hF0 : rulingCoordinate u ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (Ne.symm hxs))
  have hGf : k.tubeShear u.1 (g (u.1, rulingCoordinate u)) = rulingCoordinate u := (hg u.1 (rulingCoordinate u) hxlt).2.1
  have chi0 : k.cutoffNearOne 0 = 0 := B.cutoffNearOne_eq_zero k 0 hc (by rw [zero_sub, norm_neg, norm_one]; linarith)
  have hf0 : g (u.1, rulingCoordinate u) ≠ 0 := by
    intro h0
    rw [h0] at hGf
    apply hF0
    rw [← hGf]
    unfold Parameters.tubeShear
    rw [chi0]
    simp
  have hf1 : g (u.1, rulingCoordinate u) ≠ 1 := by
    intro h1'
    have hLe := (B.interpolatedNorm_le k (g (u.1, rulingCoordinate u)) hc hc4).2
    rw [h1', sub_self, norm_zero, mul_zero] at hLe
    rw [h1', Real.sqrt_eq_zero'.mpr hLe, mul_zero, mul_zero] at h2
    exact hx0 (norm_le_zero_iff.mp h2)
  have hLL : 0 < k.interpolatedNorm (g (u.1, rulingCoordinate u)) := B.interpolatedNorm_pos k _ hc hc4 hf1
  have hr : 0 < Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm (g (u.1, rulingCoordinate u))) := by positivity
  have hrC : ((Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm (g (u.1, rulingCoordinate u))) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr hr.ne'
  have hNle : ‖u.1 / ((Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm (g (u.1, rulingCoordinate u))) : ℝ) : ℂ)‖ ≤
      Real.exp m := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_iff₀ hr]
    exact h2
  have hp : ((u.1 / ((Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm (g (u.1, rulingCoordinate u))) : ℝ) : ℂ),
      g (u.1, rulingCoordinate u)) : ComplexTwoSpace) ∈ TubeFace.chartDomain .vertical :=
    ⟨div_ne_zero hx0 hrC, hNle.trans_lt (Real.exp_lt_exp.mpr hm), hf0, hf1⟩
  refine ⟨_, ⟨hp, hNle⟩, ?_⟩
  have hfst : (k.verticalTube ((u.1 / ((Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm (g (u.1, rulingCoordinate u))) : ℝ) : ℂ),
      g (u.1, rulingCoordinate u)) : ComplexTwoSpace)).1 = u.1 := by
    rw [verticalTube_fst]
    exact div_mul_cancel₀ _ hrC
  apply eq_of_fst_eq_of_rulingCoordinate_eq hfst (by rw [hfst]; exact hx0)
  rw [(hloc _ hp).2.2, hfst]
  exact hGf

theorem continuousAt_exp_mul_sqrt_interpolatedNorm (u : ComplexTwoSpace) (hu : u ∈ genericLocus) (hlt : ‖u.1‖ < k.cutoffRadius ^ 2) :
    ContinuousAt (fun v : ComplexTwoSpace =>
      Real.exp m * (Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm (g (v.1, rulingCoordinate v))))) u := by
  have hne : 1 - u.1 * u.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hu.2.2.1)
  have hfV : ContinuousAt rulingCoordinate u :=
    ((continuous_const.sub (continuous_fst.mul continuous_snd)).continuousAt).inv₀ hne
  have hgc : ContinuousAt g (u.1, rulingCoordinate u) := (hg u.1 (rulingCoordinate u) hlt).2.2.1.continuousAt
  have hcomp : ContinuousAt (fun v : ComplexTwoSpace => g (v.1, rulingCoordinate v)) u :=
    ContinuousAt.comp (f := fun v : ComplexTwoSpace => ((v.1, rulingCoordinate v) : ComplexTwoSpace)) hgc (continuousAt_fst.prodMk hfV)
  have hL : ContinuousAt (fun v : ComplexTwoSpace => k.interpolatedNorm (g (v.1, rulingCoordinate v))) u :=
    (B.continuous_interpolatedNorm k hc hc4).continuousAt.comp hcomp
  exact continuousAt_const.mul (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp hL))

theorem isClosedInGenericLocus_image_verticalTube : IsClosedInGenericLocus (k.verticalTube '' {p | p ∈ TubeFace.chartDomain .vertical ∧ ‖p.1‖ ≤ Real.exp m}) := by
  intro u hu hnot
  by_cases h : 1 / 2 * k.cutoffRadius ^ 2 < ‖u.1‖
  · have hev : ∀ᶠ v in 𝓝 u, 1 / 2 * k.cutoffRadius ^ 2 < ‖v.1‖ :=
      (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).mem_nhds h
    filter_upwards [hev] with v hv hvS
    exact absurd (norm_fst_le_of_mem_image_verticalTube B k hc hc4 g hg hloc m hm v hvS).1 (not_le.mpr hv)
  · replace h := not_lt.mp h
    have hc2 : 0 < k.cutoffRadius ^ 2 := by positivity
    have hlt : Real.exp m * (Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm (g (u.1, rulingCoordinate u)))) < ‖u.1‖ := by
      refine lt_of_not_ge fun h' => ?_
      exact hnot (mem_image_verticalTube_of_norm_fst_le B k hc hc4 g hg hloc m hm u hu h h')
    have hev := (continuousAt_exp_mul_sqrt_interpolatedNorm B k hc hc4 g hg hloc m hm u hu (by linarith)).eventually_lt
      (continuous_norm.comp continuous_fst).continuousAt hlt
    filter_upwards [hev] with v hv hvS
    exact absurd (norm_fst_le_of_mem_image_verticalTube B k hc hc4 g hg hloc m hm v hvS).2 (not_le.mpr hv)

end
end VerticalTubeImageClosedness

theorem verticalTubeImageClosed_of_basicCutoffProperties [Fact BasicCutoffProperties] [Fact VerticalShearEstimates] [Fact VerticalTubeLocation] : EventuallyVerticalTubeImageClosed := by
  have B : BasicCutoffProperties := Fact.out
  filter_upwards [B.eventually_isSmall (1 / 4) (by norm_num), (Fact.out : VerticalShearEstimates),
    (Fact.out : VerticalTubeLocation) (1 / 2) (by norm_num)] with k hk hV hL
  intro m hm
  obtain ⟨g, hg⟩ := hV.1
  exact VerticalTubeImageClosedness.isClosedInGenericLocus_image_verticalTube B k hk.1 hk.2.1 g hg
    (fun p hp => ⟨(hL p hp).1, (hL p hp).2.1, (hL p hp).2.2.1⟩) m hm

instance instFactVerticalTubeImageClosed [Fact BasicCutoffProperties] [Fact VerticalShearEstimates]
    [Fact VerticalTubeLocation] : Fact EventuallyVerticalTubeImageClosed := ⟨verticalTubeImageClosed_of_basicCutoffProperties⟩

end FourManifoldQuotient
