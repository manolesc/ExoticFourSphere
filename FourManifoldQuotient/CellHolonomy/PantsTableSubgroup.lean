import FourManifoldQuotient.CellHolonomy.PantsGauge

open Set unitInterval Classical Real

namespace FourManifoldQuotient
namespace PantsHolonomy

variable {G : Type} [Group G] {ρ : ℂ → ℝ} (hρc : ContinuousOn ρ {w | w ≠ 1 ∧ w ≠ -1})
  (hρp : ∀ w, w ≠ 1 → w ≠ -1 → 0 < ρ w) (K : Holonomy ↥(pantsTube ρ) G)

noncomputable def tableSubgroup : Subgroup G :=
  Subgroup.closure {loopAroundNegOne hρc hρp K, loopAroundOne hρc hρp K, meridianHolonomy hρc hρp K}

theorem gaugedHolonomy_mem_tableSubgroup_of_halfPlane {p q : ↥(pantsTube ρ)} (γ : Path p q) (θ : C(I, ℝ))
    (hθ : ∀ t, Circle.exp (θ t) = (γ t).1.2.1)
    (him : (∀ t, 0 ≤ (γ t).1.1.im) ∨ (∀ t, (γ t).1.1.im ≤ 0)) :
    (K.gaugeTransform (pantsGauge hρc hρp K)).toFun γ ∈ tableSubgroup hρc hρp K := by
  have hm : meridianHolonomy hρc hρp K ^ angleTurns θ ∈ tableSubgroup hρc hρp K :=
    zpow_mem (Subgroup.subset_closure (by simp)) _
  rcases him with h | h
  · rw [toFun_gaugeTransform_pantsGauge_of_im_nonneg hρc hρp K γ θ hθ h]; exact hm
  · rw [toFun_gaugeTransform_pantsGauge_of_im_nonpos hρc hρp K γ θ hθ h]
    exact mul_mem (mul_mem (inv_mem (lowerIntervalCorrection_mem_closure _ _ _ _)) (lowerIntervalCorrection_mem_closure _ _ _ _)) hm

noncomputable def circleComponent (γ : C(I, ↥(pantsTube ρ))) : C(I, Circle) :=
  ⟨fun t => (γ t).1.2.1, (continuous_fst.comp continuous_snd).comp
    (continuous_subtype_val.comp γ.continuous)⟩

theorem gaugedHolonomy_mem_tableSubgroup_of_re_mem_convex {T : Set ℝ} (hT : Convex ℝ T) (h1 : (1 : ℝ) ∉ T) (h2 : (-1 : ℝ) ∉ T)
    {p q : ↥(pantsTube ρ)} (γ : Path p q) (hγT : ∀ t, (γ t).1.1.re ∈ T) :
    (K.gaugeTransform (pantsGauge hρc hρp K)).toFun γ ∈ tableSubgroup hρc hρp K := by
  obtain ⟨θ, hθ⟩ := exists_continuous_angle_lift (circleComponent γ.toContinuousMap)
  let α := liftPath hρc hρp γ.toContinuousMap θ
  have hα : ∀ t, α t ∈ verticalStrip T := fun t =>
    ⟨hγT t, trivial, (liftPoint_mem_liftedTubeDomain hρp (γ t) (θ t)).2.2.1, (liftPoint_mem_liftedTubeDomain hρp (γ t) (θ t)).2.2.2⟩
  let f := liftedCovering hρc hρp (verticalStrip_subset_liftedTubeDomain h1 h2)
  have hc : StarConvex ℝ (α 0) (verticalStrip T) := (convex_verticalStrip hT).starConvex (hα 0)
  let Kg := K.gaugeTransform (pantsGauge hρc hρp K)
  have e := toFun_eq_liftPotential_inv_mul_liftPotential Kg hc (hα 0) f γ α hα
    (fun t => (liftedCovering_liftPoint hρc hρp (verticalStrip_subset_liftedTubeDomain h1 h2) (γ t) (θ t) (hα t) (hθ t)).symm)
  set P := liftPotential Kg f (α 0) with hP
  have segok : ∀ x y, x ∈ verticalStrip T → y ∈ verticalStrip T →
      (0 ≤ x.1.im ∧ 0 ≤ y.1.im) ∨ (x.1.im ≤ 0 ∧ y.1.im ≤ 0) → (P x)⁻¹ * P y ∈ tableSubgroup hρc hρp K := by
    intro x y hx hy hs
    have hseg := segmentMap_mem_of_convex (convex_verticalStrip hT) hx hy
    have e2 := toFun_eq_liftPotential_inv_mul_liftPotential Kg hc (hα 0) f (pathOfLift f (segmentMap x y) hseg) (segmentMap x y) hseg (fun t => rfl)
    have e3 : (P x)⁻¹ * P y = Kg.toFun (pathOfLift f (segmentMap x y) hseg) := by rw [e2, segmentMap_zero, segmentMap_one]
    rw [e3]
    refine gaugedHolonomy_mem_tableSubgroup_of_halfPlane hρc hρp K _ ⟨fun t => (segmentMap x y t).2.1, by fun_prop⟩ (fun t => rfl) ?_
    have him : ∀ t : I, (segmentMap x y t).1.im = (1 - (t : ℝ)) * x.1.im + (t : ℝ) * y.1.im := by
      intro t; simp; ring
    have ht0 := fun t : I => t.2.1
    have ht1 := fun t : I => t.2.2
    rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; intro t
      show 0 ≤ (segmentMap x y t).1.im
      rw [him]; nlinarith [ht0 t, ht1 t]
    · right; intro t
      show (segmentMap x y t).1.im ≤ 0
      rw [him]; nlinarith [ht0 t, ht1 t]
  have hre : ∀ x : LiftedTubeCoords, x ∈ verticalStrip T → (((x.1.re : ℂ), x.2) : LiftedTubeCoords) ∈ verticalStrip T := fun x hx =>
    ⟨by simpa using hx.1, hx.2⟩
  have hr0 : ∀ x : LiftedTubeCoords, (((x.1.re : ℂ), x.2) : LiftedTubeCoords).1.im = 0 := fun x => by simp
  have side : ∀ x : LiftedTubeCoords, x ∈ verticalStrip T → (P x)⁻¹ * P ((x.1.re : ℂ), x.2) ∈ tableSubgroup hρc hρp K := by
    intro x hx
    apply segok _ _ hx (hre x hx)
    rcases le_total 0 x.1.im with h | h
    · left; exact ⟨h, (hr0 x).ge⟩
    · right; exact ⟨h, (hr0 x).le⟩
  have mid : ∀ x y : LiftedTubeCoords, x ∈ verticalStrip T → y ∈ verticalStrip T →
      (P ((x.1.re : ℂ), x.2))⁻¹ * P ((y.1.re : ℂ), y.2) ∈ tableSubgroup hρc hρp K := fun x y hx hy =>
    segok _ _ (hre x hx) (hre y hy) (Or.inl ⟨(hr0 x).ge, (hr0 y).ge⟩)
  change Kg.toFun γ ∈ _
  rw [e]
  have := mul_mem (mul_mem (side _ (hα 0)) (mid _ _ (hα 0) (hα 1))) (inv_mem (side _ (hα 1)))
  convert this using 1
  group

theorem gaugedHolonomy_mem_tableSubgroup {p q : ↥(pantsTube ρ)} (γ : Path p q) :
    (K.gaugeTransform (pantsGauge hρc hρp K)).toFun γ ∈ tableSubgroup hρc hρp K := by
  have him : Continuous fun p : ↥(pantsTube ρ) => p.1.1.im :=
    Complex.continuous_im.comp (continuous_fst.comp continuous_subtype_val)
  have hre : Continuous fun p : ↥(pantsTube ρ) => p.1.1.re :=
    Complex.continuous_re.comp (continuous_fst.comp continuous_subtype_val)
  let W : Fin 5 → Set ↥(pantsTube ρ) := ![{p | 0 < p.1.1.im}, {p | p.1.1.im < 0},
    {p | p.1.1.re ∈ Iio (-1)}, {p | p.1.1.re ∈ Ioo (-1) 1}, {p | p.1.1.re ∈ Ioi 1}]
  have hWo : ∀ i, IsOpen (W i) := by
    intro i
    fin_cases i
    · exact isOpen_lt continuous_const him
    · exact isOpen_lt him continuous_const
    · exact isOpen_Iio.preimage hre
    · exact isOpen_Ioo.preimage hre
    · exact isOpen_Ioi.preimage hre
  have hcov : ∀ p, ∃ i, p ∈ W i := by
    intro p
    obtain ⟨h1, h2, -, -⟩ := p.2
    rcases lt_trichotomy p.1.1.im 0 with h | h | h
    · exact ⟨1, h⟩
    · have hne : ∀ x : ℝ, p.1.1.re = x → p.1.1 = x := fun x hx => Complex.ext (by simpa using hx)
        (by simpa using h)
      rcases lt_trichotomy p.1.1.re (-1) with h3 | h3 | h3
      · exact ⟨2, h3⟩
      · exact absurd (by rw [hne _ h3]; simp) h2
      · rcases lt_trichotomy p.1.1.re 1 with h4 | h4 | h4
        · exact ⟨3, h3, h4⟩
        · exact absurd (by rw [hne _ h4]; simp) h1
        · exact ⟨4, h4⟩
    · exact ⟨0, h⟩
  refine Holonomy.toFun_mem_of_isOpen_cover _ W hWo hcov (tableSubgroup hρc hρp K).toSubmonoid ?_ γ
  intro i p q γ hγ
  obtain ⟨θ, hθ⟩ := exists_continuous_angle_lift (circleComponent γ.toContinuousMap)
  fin_cases i
  · exact gaugedHolonomy_mem_tableSubgroup_of_halfPlane hρc hρp K γ θ hθ (Or.inl fun t => (hγ t).le)
  · exact gaugedHolonomy_mem_tableSubgroup_of_halfPlane hρc hρp K γ θ hθ (Or.inr fun t => (hγ t).le)
  · exact gaugedHolonomy_mem_tableSubgroup_of_re_mem_convex hρc hρp K (convex_Iio _) (by norm_num) (by norm_num) γ hγ
  · exact gaugedHolonomy_mem_tableSubgroup_of_re_mem_convex hρc hρp K (convex_Ioo _ _) (by norm_num) (by norm_num) γ hγ
  · exact gaugedHolonomy_mem_tableSubgroup_of_re_mem_convex hρc hρp K (convex_Ioi _) (by norm_num) (by norm_num) γ hγ

end PantsHolonomy
end FourManifoldQuotient
