import FourManifoldQuotient.CellHolonomy.TorusDiskParametrization

open scoped Manifold ContDiff
open Set Metric unitInterval

namespace FourManifoldQuotient
namespace MeridianCoverHolonomy

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {c : TubularInvolution X}
  {A : Matrix (Fin 2) (Fin 2) ℤ} {Sg : Type} [TopologicalSpace Sg] [ChartedSpace RealFourSpace Sg]
  (Fl : QuotientFilling c A Sg)

theorem quotientMap_mem_compl_zeroSectionTorus {x : X} (hx : c.involution x ≠ x) : Fl.quotientMap x ∈ (zeroSectionTorus Fl.solidTorusMap)ᶜ := by
  rintro ⟨t, ht⟩
  exact Fl.quotientMap_ne_solidTorusMap_zero x t hx ht.symm

theorem quotientMap_involution {x : X} (hx : c.involution x ≠ x) : Fl.quotientMap (c.involution x) = Fl.quotientMap x := by
  have h2 : c.involution (c.involution x) ≠ c.involution x := by rw [c.involution_involution]; exact fun h => hx h.symm
  exact ((Fl.quotientMap_eq_iff x (c.involution x) hx h2).2 (Or.inr rfl)).symm

theorem involution_tube_ne (t : CircleProdCircle) {w : ℂ} (h0 : w ≠ 0) (h1 : ‖w‖ < 1) :
    c.involution (c.tube (t, w)) ≠ c.tube (t, w) := by
  rw [c.involution_tube_eq_tube_neg t w h1]
  intro h
  have h2 := c.tube_injOn (by simpa using h1 : (t, -w) ∈ (univ : Set CircleProdCircle) ×ˢ ball (0 : ℂ) 1)
    (by simpa using h1 : (t, w) ∈ (univ : Set CircleProdCircle) ×ˢ ball (0 : ℂ) 1) h
  have h3 : -w = w := congrArg Prod.snd h2
  exact h0 (by linear_combination (-(1 : ℂ) / 2) * h3)

theorem quotientMap_tube_neg (t : CircleProdCircle) {w : ℂ} (h0 : w ≠ 0) (h1 : ‖w‖ < 1) :
    Fl.quotientMap (c.tube (t, -w)) = Fl.quotientMap (c.tube (t, w)) := by
  rw [← c.involution_tube_eq_tube_neg t w h1, quotientMap_involution Fl (involution_tube_ne t h0 h1)]

abbrev ZeroSectionTorusCompl := ↥(zeroSectionTorus Fl.solidTorusMap)ᶜ

noncomputable def coverMap : C(↥angleRadiusDomain, ZeroSectionTorusCompl Fl) where
  toFun p := ⟨Fl.quotientMap (c.tube (torusDiskParam p.1)), quotientMap_mem_compl_zeroSectionTorus Fl (involution_tube_ne _ (torusDiskParam_snd_ne_zero p.1 p.2) (norm_torusDiskParam_snd_lt_one p.1 p.2))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro p
    have hp := involution_tube_ne (c := c) (torusDiskParam p.1).1 (torusDiskParam_snd_ne_zero p.1 p.2) (norm_torusDiskParam_snd_lt_one p.1 p.2)
    have h1 : ContinuousAt Fl.quotientMap (c.tube (torusDiskParam p.1)) := (Fl.quotientMap_isLocalDiffeomorphAt _ hp).contMDiffAt.continuousAt
    have h2 : ContinuousAt c.tube (torusDiskParam p.1) :=
      (c.tube_isLocalDiffeomorphAt _ _ (norm_torusDiskParam_snd_lt_one p.1 p.2)).contMDiffAt.continuousAt
    exact h1.comp (x := p) (f := c.tube ∘ torusDiskParam ∘ Subtype.val) (h2.comp (x := p) (f := torusDiskParam ∘ Subtype.val)
      ((continuous_torusDiskParam.comp continuous_subtype_val).continuousAt))

theorem coverMap_apply (p : ↥angleRadiusDomain) : (coverMap Fl p).1 = Fl.quotientMap (c.tube (torusDiskParam p.1)) := rfl

def domainSegment (p p' : ↥angleRadiusDomain) : C(I, ↥angleRadiusDomain) where
  toFun s := ⟨p.1 + (s : ℝ) • (p'.1 - p.1), convex_angleRadiusDomain.add_smul_sub_mem p.2 p'.2 s.2⟩
  continuous_toFun :=
    (continuous_const.add (continuous_subtype_val.smul continuous_const)).subtype_mk _

theorem domainSegment_zero (p p' : ↥angleRadiusDomain) : domainSegment p p' 0 = p := by apply Subtype.ext; simp [domainSegment]
theorem domainSegment_one (p p' : ↥angleRadiusDomain) : domainSegment p p' 1 = p' := by apply Subtype.ext; simp [domainSegment]

def domainSegmentPath (p p' : ↥angleRadiusDomain) : Path p p' := ⟨domainSegment p p', domainSegment_zero p p', domainSegment_one p p'⟩

variable {G : Type} [Group G] (H : Holonomy (ZeroSectionTorusCompl Fl) G)

noncomputable def segmentHolonomy (p p' : ↥angleRadiusDomain) : G := H.toFun ((domainSegmentPath p p').map (coverMap Fl).continuous)

theorem toFun_eq_segmentHolonomy (α : C(I, ↥angleRadiusDomain)) {e e' : ZeroSectionTorusCompl Fl} (γ : Path e e') (hγ : ∀ s, γ s = coverMap Fl (α s)) :
    H.toFun γ = segmentHolonomy Fl H (α 0) (α 1) := by
  have h0 : e = coverMap Fl (α 0) := by rw [← hγ 0, γ.source]
  have h1 : e' = coverMap Fl (α 1) := by rw [← hγ 1, γ.target]
  rw [segmentHolonomy, ← H.toFun_cast ((domainSegmentPath (α 0) (α 1)).map (coverMap Fl).continuous) h0 h1]
  exact H.toFun_eq_of_factor_convex convex_angleRadiusDomain (coverMap Fl) α (domainSegment (α 0) (α 1)) (domainSegment_zero _ _).symm
    (domainSegment_one _ _).symm γ _ hγ (fun s => rfl)

noncomputable def coverMapPath (α : C(I, ↥angleRadiusDomain)) : Path (coverMap Fl (α 0)) (coverMap Fl (α 1)) where
  toFun s := coverMap Fl (α s)
  continuous_toFun := (coverMap Fl).continuous.comp α.continuous
  source' := rfl
  target' := rfl

theorem toFun_coverMapPath (α : C(I, ↥angleRadiusDomain)) : H.toFun (coverMapPath Fl α) = segmentHolonomy Fl H (α 0) (α 1) :=
  toFun_eq_segmentHolonomy Fl H α _ (fun _ => rfl)

theorem segmentHolonomy_mul (p p' p'' : ↥angleRadiusDomain) : segmentHolonomy Fl H p p' * segmentHolonomy Fl H p' p'' = segmentHolonomy Fl H p p'' := by
  rw [segmentHolonomy, segmentHolonomy, ← H.map_trans, ← Path.map_trans]
  have := toFun_eq_segmentHolonomy Fl H ((domainSegmentPath p p').trans (domainSegmentPath p' p'')).toContinuousMap
    (((domainSegmentPath p p').trans (domainSegmentPath p' p'')).map (coverMap Fl).continuous) (fun s => rfl)
  simpa using this

theorem segmentHolonomy_self (p : ↥angleRadiusDomain) : segmentHolonomy Fl H p p = 1 := by
  have := segmentHolonomy_mul Fl H p p p
  simpa using this

theorem segmentHolonomy_eq_inv_symm (p p' : ↥angleRadiusDomain) : segmentHolonomy Fl H p p' = (segmentHolonomy Fl H p' p)⁻¹ :=
  eq_inv_of_mul_eq_one_left ((segmentHolonomy_mul Fl H p p' p).trans (segmentHolonomy_self Fl H p))

def IsDeckTranslation (a b d : ℝ) : Prop := ∀ p : ↥angleRadiusDomain, coverMap Fl (translateAngles p a b d) = coverMap Fl p

theorem segmentHolonomy_translateAngles {a b d : ℝ} (hD : IsDeckTranslation Fl a b d) (p p' : ↥angleRadiusDomain) :
    segmentHolonomy Fl H (translateAngles p a b d) (translateAngles p' a b d) = segmentHolonomy Fl H p p' := by
  unfold segmentHolonomy
  apply H.toFun_eq_of_coe_eq
  funext s
  show coverMap Fl (domainSegment (translateAngles p a b d) (translateAngles p' a b d) s) = coverMap Fl (domainSegment p p' s)
  have : domainSegment (translateAngles p a b d) (translateAngles p' a b d) s = translateAngles (domainSegment p p' s) a b d := by
    apply Subtype.ext
    ext <;> simp [domainSegment, translateAngles] <;> ring
  rw [this, hD]

theorem segmentHolonomy_translateAngles_independent (hcomm : ∀ x y : G, x * y = y * x) {a b d : ℝ} (hD : IsDeckTranslation Fl a b d)
    (p p' : ↥angleRadiusDomain) : segmentHolonomy Fl H p' (translateAngles p' a b d) = segmentHolonomy Fl H p (translateAngles p a b d) := by
  have e1 : segmentHolonomy Fl H p' (translateAngles p' a b d) =
      segmentHolonomy Fl H p' p * segmentHolonomy Fl H p (translateAngles p a b d) * segmentHolonomy Fl H (translateAngles p a b d) (translateAngles p' a b d) := by
    rw [segmentHolonomy_mul, segmentHolonomy_mul]
  rw [e1, segmentHolonomy_translateAngles Fl H hD, hcomm (segmentHolonomy Fl H p' p), mul_assoc, segmentHolonomy_mul, segmentHolonomy_self, mul_one]

theorem isDeckTranslation_intCast_mul {a b d : ℝ} (hD : IsDeckTranslation Fl a b d) (n : ℤ) :
    IsDeckTranslation Fl ((n : ℝ) * a) ((n : ℝ) * b) ((n : ℝ) * d) := by
  induction n using Int.induction_on with
  | zero => intro p; simp only [Int.cast_zero, zero_mul, translateAngles_zero]
  | succ i ih =>
    intro p
    have e : translateAngles p ((((i : ℤ) + 1 : ℤ) : ℝ) * a) ((((i : ℤ) + 1 : ℤ) : ℝ) * b)
        ((((i : ℤ) + 1 : ℤ) : ℝ) * d) =
        translateAngles (translateAngles p (((i : ℤ) : ℝ) * a) (((i : ℤ) : ℝ) * b) (((i : ℤ) : ℝ) * d)) a b d := by
      rw [translateAngles_translateAngles]; congr 1 <;> push_cast <;> ring
    rw [e, hD, ih]
  | pred i ih =>
    intro p
    have e : translateAngles (translateAngles p (((-(i : ℤ) - 1 : ℤ)) * a) (((-(i : ℤ) - 1 : ℤ)) * b)
        (((-(i : ℤ) - 1 : ℤ)) * d)) a b d =
        translateAngles p (((-(i : ℤ) : ℤ) : ℝ) * a) (((-(i : ℤ) : ℤ) : ℝ) * b) (((-(i : ℤ) : ℤ) : ℝ) * d) := by
      rw [translateAngles_translateAngles]; congr 1 <;> push_cast <;> ring
    rw [← hD, e, ih]

theorem segmentHolonomy_translateAngles_zpow (hcomm : ∀ x y : G, x * y = y * x) {a b d : ℝ} (hD : IsDeckTranslation Fl a b d) (n : ℤ)
    (p : ↥angleRadiusDomain) :
    segmentHolonomy Fl H p (translateAngles p ((n : ℝ) * a) ((n : ℝ) * b) ((n : ℝ) * d)) = segmentHolonomy Fl H p (translateAngles p a b d) ^ n := by
  induction n using Int.induction_on generalizing p with
  | zero => simp only [Int.cast_zero, zero_mul, translateAngles_zero, segmentHolonomy_self, zpow_zero]
  | succ i ih =>
    have e : translateAngles p ((((i : ℤ) + 1 : ℤ) : ℝ) * a) ((((i : ℤ) + 1 : ℤ) : ℝ) * b)
        ((((i : ℤ) + 1 : ℤ) : ℝ) * d) =
        translateAngles (translateAngles p (((i : ℤ) : ℝ) * a) (((i : ℤ) : ℝ) * b) (((i : ℤ) : ℝ) * d)) a b d := by
      rw [translateAngles_translateAngles]; congr 1 <;> push_cast <;> ring
    rw [e, ← segmentHolonomy_mul Fl H p (translateAngles p (((i : ℤ) : ℝ) * a) (((i : ℤ) : ℝ) * b) (((i : ℤ) : ℝ) * d)),
      ih, segmentHolonomy_translateAngles_independent Fl H hcomm hD p (translateAngles p (((i : ℤ) : ℝ) * a) (((i : ℤ) : ℝ) * b) (((i : ℤ) : ℝ) * d)),
      zpow_add_one]
  | pred i ih =>
    have e : translateAngles (translateAngles p (((-(i : ℤ) - 1 : ℤ)) * a) (((-(i : ℤ) - 1 : ℤ)) * b)
        (((-(i : ℤ) - 1 : ℤ)) * d)) a b d =
        translateAngles p (((-(i : ℤ) : ℤ) : ℝ) * a) (((-(i : ℤ) : ℤ) : ℝ) * b) (((-(i : ℤ) : ℤ) : ℝ) * d) := by
      rw [translateAngles_translateAngles]; congr 1 <;> push_cast <;> ring
    rw [← segmentHolonomy_mul Fl H p (translateAngles (translateAngles p (((-(i : ℤ) - 1 : ℤ)) * a) (((-(i : ℤ) - 1 : ℤ)) * b)
        (((-(i : ℤ) - 1 : ℤ)) * d)) a b d), segmentHolonomy_eq_inv_symm Fl H (translateAngles _ a b d), segmentHolonomy_translateAngles_independent Fl H hcomm hD p,
      e, ih, zpow_sub_one]

theorem isDeckTranslation_secondAngle_two_pi : IsDeckTranslation Fl 0 (2 * Real.pi) 0 := by
  intro p; apply Subtype.ext
  have hp : Circle.exp (p.1.2.1 + 2 * Real.pi) = Circle.exp p.1.2.1 := Circle.periodic_exp _
  simp only [coverMap_apply, torusDiskParam, translateAngles, add_zero, hp]

theorem isDeckTranslation_diskAngle_pi : IsDeckTranslation Fl 0 0 Real.pi := by
  intro p; apply Subtype.ext
  have h : torusDiskParam (translateAngles p 0 0 Real.pi).1 = ((torusDiskParam p.1).1, -(torusDiskParam p.1).2) := by
    simp [torusDiskParam, translateAngles, Circle.exp_add, Circle.coe_exp, Complex.exp_pi_mul_I]
  rw [coverMap_apply, coverMap_apply, h]
  exact quotientMap_tube_neg Fl _ (torusDiskParam_snd_ne_zero p.1 p.2) (norm_torusDiskParam_snd_lt_one p.1 p.2)

end

end MeridianCoverHolonomy
end FourManifoldQuotient
