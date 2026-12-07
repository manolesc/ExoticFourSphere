import MonopoleEquations.BubbleTreeModels.BadParameterMap
open scoped ContDiff Topology
open Metric Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations.SignedZeroCountHomotopy
namespace ChartBumpFamily

variable {r : ℕ} {Y : Type} [TopologicalSpace Y] {K : FibredBundleSection r Y} {O : Set Y} (D : ChartBumpFamily K O) (a : ℝ)

theorem det_fderiv_badParameterMap_eq_zero_of_mem_criticalSet (b : Fin D.card) (x : Fin D.card → StandardInnerSpace r) (hx : x ∈ D.criticalSet a b) :
    (fderiv ℝ (D.badParameterMap a b) x).det = 0 := by
  obtain ⟨hU, -, hdet⟩ := hx
  set g0 := D.perturbedSectionInChart a b (Function.update x b 0) with hg0def
  have hg0 : DifferentiableAt ℝ g0 (x b) := D.differentiableAt_perturbedSectionInChart a b _ hU
  have hker := LinearMap.det_eq_zero_iff_ker_ne_bot.1 hdet
  obtain ⟨v, hv1, hv0⟩ := (Submodule.ne_bot_iff _).1 hker
  have hv : fderiv ℝ g0 (x b) v = 0 := hv1
  let ℓ : ℝ → Fin D.card → StandardInnerSpace r := fun t => x + t • (Pi.single b v : Fin D.card → StandardInnerSpace r)
  have hℓ : HasDerivAt ℓ ((Pi.single b v : Fin D.card → StandardInnerSpace r)) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const ((Pi.single b v : Fin D.card → StandardInnerSpace r))).const_add x
    rw [one_smul] at this; exact this
  have h1 : HasDerivAt (D.badParameterMap a b ∘ ℓ) (fderiv ℝ (D.badParameterMap a b) x ((Pi.single b v : Fin D.card → StandardInnerSpace r))) 0 :=
    (D.differentiableAt_badParameterMap a b hU).hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ (by simp [ℓ])
  have hline : HasDerivAt (fun t : ℝ => x b + t • v) v 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (x b)
    rw [one_smul] at this; exact this
  have hq : HasDerivAt (fun t : ℝ => g0 (x b + t • v)) (fderiv ℝ g0 (x b) v) 0 :=
    hg0.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  rw [hv] at hq
  let ρ : ℝ → Fin D.card → StandardInnerSpace r := fun t => x + Pi.single b (-(g0 (x b + t • v)) - x b)
  have h2 : D.badParameterMap a b ∘ ℓ = ρ := by
    funext t
    have e1 : Function.update (ℓ t) b 0 = Function.update x b 0 := by
      funext c
      by_cases h : c = b
      · subst h; simp
      · simp [Function.update_of_ne h, ℓ, h]
    have e2 : ℓ t b = x b + t • v := by simp [ℓ]
    simp only [Function.comp, badParameterMap, e1, e2, ρ, hg0def]
    funext c
    by_cases h : c = b
    · subst h; simp [ℓ]
    · simp [ℓ, h]
  have h3 : HasDerivAt ρ 0 0 := by
    have := (hasDerivAt_const (0 : ℝ) x).add
      ((ContinuousLinearMap.single ℝ (fun _ : Fin D.card => StandardInnerSpace r) b).hasFDerivAt.comp_hasDerivAt 0
        (hq.neg.sub_const (x b)))
    refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp [ρ]
  rw [← h2] at h3
  have h4 : fderiv ℝ (D.badParameterMap a b) x ((Pi.single b v : Fin D.card → StandardInnerSpace r)) = 0 := h1.unique h3
  rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot]
  intro hbot
  have := (Submodule.eq_bot_iff _).1 hbot ((Pi.single b v : Fin D.card → StandardInnerSpace r)) h4
  exact hv0 (by simpa using this)

theorem volume_badParameterMap_image_criticalSet (b : Fin D.card) : volume (D.badParameterMap a b '' D.criticalSet a b) = 0 :=
  addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (fun x hx => (D.differentiableAt_badParameterMap a b hx.1).hasFDerivAt.hasFDerivWithinAt) (fun x hx => D.det_fderiv_badParameterMap_eq_zero_of_mem_criticalSet a b x hx)

theorem exists_norm_lt_not_mem_image_criticalSet {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Fin D.card → StandardInnerSpace r, ‖w‖ < ε ∧ ∀ b, w ∉ D.badParameterMap a b '' D.criticalSet a b := by
  by_contra h
  push Not at h
  have hsub : ball (0 : Fin D.card → StandardInnerSpace r) ε ⊆ ⋃ b, D.badParameterMap a b '' D.criticalSet a b := by
    intro w hw
    obtain ⟨b, hb⟩ := h w (mem_ball_zero_iff.1 hw)
    exact mem_iUnion.2 ⟨b, hb⟩
  have h0 : volume (ball (0 : Fin D.card → StandardInnerSpace r) ε) = 0 :=
    measure_mono_null hsub (measure_iUnion_null fun b => D.volume_badParameterMap_image_criticalSet a b)
  exact (measure_ball_pos volume (0 : Fin D.card → StandardInnerSpace r) hε).ne' h0

end ChartBumpFamily
end MonopoleEquations.SignedZeroCountHomotopy
