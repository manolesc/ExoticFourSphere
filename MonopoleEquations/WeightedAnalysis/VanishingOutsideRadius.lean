import MonopoleEquations.WeightedAnalysis.ScaledDerivBoundedTimeDeriv
open scoped Topology ContDiff Nat
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace TameFamilyCalculus
open WeightedPuncturedPlane

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem IsJointlySmooth.iteratedFDeriv_spatial {β : ℝ → ℂ → X} (hβ : IsJointlySmooth β) (j : ℕ) :
    IsJointlySmooth fun t z => iteratedFDeriv ℝ j (β t) z := by
  induction j with
  | zero =>
    have h := (continuousMultilinearCurryFin0 ℝ ℂ X).symm.contDiff (n := ∞).comp_contDiffOn hβ
    exact h
  | succ j ih =>
    have h := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => ℂ) X).symm.contDiff
      (n := ∞) |>.comp_contDiffOn ih.fderiv_plane
    exact h

theorem continuousOn_prod_scaledJetNormSq (hW : ScaleFunctionsProperties) {β : ℝ → ℂ → X} (hβ : IsJointlySmooth β) (k : ℕ) :
    ContinuousOn (fun q : ℝ × ℂ => scaledJetNormSq k (β q.1) q.2) (univ ×ˢ originComplement) := by
  show ContinuousOn (fun q : ℝ × ℂ => ∑ j ∈ Finset.range (k + 1),
    (lengthScale q.2 ^ j * ‖iteratedFDeriv ℝ j (β q.1) q.2‖) ^ 2) _
  refine continuousOn_finsetSum _ fun j _ => ?_
  exact ((((continuousOn_lengthScale hW).comp continuousOn_snd fun q hq => hq.2).pow j).mul
    (hβ.iteratedFDeriv_spatial j).continuousOn.norm).pow 2

def VanishesOutsideRadius (R : ℝ) (β : ℝ → ℂ → X) : Prop := ∀ t, ∀ z ∈ originComplement, R < slowWeight z → β t z = 0

theorem VanishesOutsideRadius.vanishesOutsideRadius_timeDeriv {R : ℝ} {β : ℝ → ℂ → X} (h : VanishesOutsideRadius R β) : VanishesOutsideRadius R (timeDeriv β) := fun t z hz hr => by
  show deriv (fun s => β s z) t = 0
  have : (fun s => β s z) = fun _ => 0 := funext fun s => h s z hz hr
  rw [this, deriv_const]

theorem VanishesOutsideRadius.iterate_timeDeriv {R : ℝ} {β : ℝ → ℂ → X} (h : VanishesOutsideRadius R β) (i : ℕ) : VanishesOutsideRadius R (timeDeriv^[i] β) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.vanishesOutsideRadius_timeDeriv

theorem isLocallyUniformlyScaledDerivBounded_of_vanishesOutsideRadius (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) {R : ℝ} {β : ℝ → ℂ → X} (hβ : IsJointlySmooth β) (h : VanishesOutsideRadius R β)
    (p : ℝ) : IsLocallyUniformlyScaledDerivBounded p β := by
  intro k T
  have hK : IsCompact (Icc (-T) T ×ˢ {z | z ∈ originComplement ∧ slowWeight z ≤ R}) :=
    isCompact_Icc.prod (hW.2.2.2.2.2.2.2.2.2.1 R)
  have hc : ContinuousOn (fun q : ℝ × ℂ => scaledJetNormSq k (β q.1) q.2 / slowWeight q.2 ^ (2 * p))
      (Icc (-T) T ×ˢ {z | z ∈ originComplement ∧ slowWeight z ≤ R}) :=
    ((continuousOn_prod_scaledJetNormSq hW hβ k).div ((continuousOn_slowWeight_rpow hW _).comp continuousOn_snd fun q hq => hq.2)
      fun q _ => (slowWeight_rpow_pos hW _ _).ne').mono fun q hq => ⟨mem_univ _, hq.2.1⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max C 0, fun t ht z hz => ?_⟩
  by_cases hR : slowWeight z ≤ R
  · have h1 := hC (t, z) ⟨abs_le.1 ht, hz, hR⟩
    rw [Real.norm_eq_abs] at h1
    have : scaledJetNormSq k (β t) z / slowWeight z ^ (2 * p) ≤ max C 0 :=
      (le_abs_self _).trans (h1.trans (le_max_left _ _))
    rwa [div_le_iff₀ (slowWeight_rpow_pos hW z _)] at this
  · have he : β t =ᶠ[𝓝 z] fun _ => (0 : X) := by
      filter_upwards [(isOpen_puncturedPlane_inter_slowWeight_preimage_Ioi hW R).mem_nhds ⟨hz, not_le.1 hR⟩] with w hw
      exact h t w hw.1 hw.2
    rw [scaledJetNormSq_congr_of_eventuallyEq hJ k he, scaledJetNormSq_const, norm_zero]
    have := slowWeight_rpow_pos hW z (2 * p)
    have : (0 : ℝ) ≤ max C 0 := le_max_right _ _
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

theorem isScaledDerivBoundedFamily_of_vanishesOutsideRadius (hW : ScaleFunctionsProperties) (hJ : ScaledJetCalculus) {R p : ℝ} {β : ℝ → ℂ → X} (hβ : IsJointlySmooth β)
    (h : VanishesOutsideRadius R β) : IsScaledDerivBoundedFamily p β :=
  isScaledDerivBoundedFamily_iff.2 ⟨hβ, fun i => isLocallyUniformlyScaledDerivBounded_of_vanishesOutsideRadius hW hJ (hβ.timeDeriv_iterate i) (h.iterate_timeDeriv i) p⟩

end TameFamilyCalculus
end MonopoleEquations
