import FourManifoldQuotient.CellHolonomy.StandardHolonomyJumps
import FourManifoldQuotient.CellHolonomy.HolonomyBasic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open scoped Manifold ContDiff
open Set Metric

namespace FourManifoldQuotient
namespace MeridianCoverHolonomy

section
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y]

theorem isLocalHomeomorphOn_of_isLocalDiffeomorphAt (f : CircleProdCircle × ℂ → Y)
    (hloc : ∀ t z, ‖z‖ < 1 → IsLocalDiffeomorphAt modelWithCornersTorusComplex J ∞ f (t, z)) :
    IsLocalHomeomorphOn f (univ ×ˢ ball (0 : ℂ) 1) := by
  apply IsLocalDiffeomorphOn.isLocalHomeomorphOn (I := modelWithCornersTorusComplex) (J := J) (n := ∞)
  rintro ⟨⟨t, z⟩, -, hz⟩
  exact hloc t z (by simpa using hz)

theorem isTorusTubeEmbedding_of_injOn (f : CircleProdCircle × ℂ → Y) (hinj : InjOn f (univ ×ˢ ball 0 1))
    (hloc : IsLocalHomeomorphOn f (univ ×ˢ ball (0 : ℂ) 1)) : IsTorusTubeEmbedding f := by
  have hS : IsOpen ((univ : Set CircleProdCircle) ×ˢ ball (0 : ℂ) 1) := isOpen_univ.prod isOpen_ball
  have h1 : IsLocalHomeomorph (fun p : ↥((univ : Set CircleProdCircle) ×ˢ ball (0 : ℂ) 1) => f p.1) := by
    rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
    exact hloc.comp (hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn)
      (fun p _ => p.2)
  exact ⟨h1.isOpenEmbedding_of_injective fun p p' h => Subtype.ext (hinj p.2 p'.2 h)⟩

end

open unitInterval

def angleRadiusDomain : Set (ℝ × ℝ × ℝ × ℝ) := univ ×ˢ univ ×ˢ univ ×ˢ Ioo (0 : ℝ) 1

theorem convex_angleRadiusDomain : Convex ℝ angleRadiusDomain :=
  convex_univ.prod (convex_univ.prod (convex_univ.prod (convex_Ioo 0 1)))

theorem mem_angleRadiusDomain {c : ℝ × ℝ × ℝ × ℝ} : c ∈ angleRadiusDomain ↔ 0 < c.2.2.2 ∧ c.2.2.2 < 1 := by
  simp [angleRadiusDomain]

noncomputable def torusDiskParam (c : ℝ × ℝ × ℝ × ℝ) : CircleProdCircle × ℂ :=
  ((Circle.exp c.1, Circle.exp c.2.1), (c.2.2.2 : ℂ) * Circle.exp c.2.2.1)

theorem continuous_torusDiskParam : Continuous torusDiskParam := by
  unfold torusDiskParam
  have := Circle.exp.continuous
  fun_prop

theorem norm_torusDiskParam_snd (c : ℝ × ℝ × ℝ × ℝ) (h : c ∈ angleRadiusDomain) : ‖(torusDiskParam c).2‖ = c.2.2.2 := by
  rw [mem_angleRadiusDomain] at h
  simp [torusDiskParam, abs_of_pos h.1]

theorem torusDiskParam_snd_ne_zero (c : ℝ × ℝ × ℝ × ℝ) (h : c ∈ angleRadiusDomain) : (torusDiskParam c).2 ≠ 0 := by
  intro h0
  have := norm_torusDiskParam_snd c h
  rw [h0, norm_zero] at this
  exact (mem_angleRadiusDomain.1 h).1.ne this

theorem norm_torusDiskParam_snd_lt_one (c : ℝ × ℝ × ℝ × ℝ) (h : c ∈ angleRadiusDomain) : ‖(torusDiskParam c).2‖ < 1 := by
  rw [norm_torusDiskParam_snd c h]; exact (mem_angleRadiusDomain.1 h).2

def translateAngles (c : ↥angleRadiusDomain) (a b d : ℝ) : ↥angleRadiusDomain :=
  ⟨(c.1.1 + a, c.1.2.1 + b, c.1.2.2.1 + d, c.1.2.2.2), mem_angleRadiusDomain.2 (mem_angleRadiusDomain.1 c.2)⟩

theorem translateAngles_translateAngles (c : ↥angleRadiusDomain) (a b d a' b' d' : ℝ) :
    translateAngles (translateAngles c a b d) a' b' d' = translateAngles c (a + a') (b + b') (d + d') := by
  apply Subtype.ext; simp [translateAngles, add_assoc]

theorem translateAngles_zero (c : ↥angleRadiusDomain) : translateAngles c 0 0 0 = c := by
  apply Subtype.ext; simp [translateAngles]

end MeridianCoverHolonomy
end FourManifoldQuotient
