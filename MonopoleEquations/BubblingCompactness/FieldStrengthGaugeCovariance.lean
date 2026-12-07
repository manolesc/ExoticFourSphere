import MonopoleEquations.BubblingCompactness.GaugeTransformDerivatives
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeTransformCovariance
variable {r s : ℕ} {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace} {A : GaugePotential r s} {g : RealFourSpace → GaugeAmbientAlgebra r s}

theorem toGaugeAlgebra_fieldStrength (B : GaugePotential r s) (i j : Fin 4) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (fieldStrength e B x i j) =
    InfinitesimalGaugeAlgebra.toGaugeAlgebra (e.directionalDeriv i (fun y => B y j) x) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (e.directionalDeriv j (fun y => B y i) x) +
      (InfinitesimalGaugeAlgebra.toGaugeAlgebra (B x i) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (B x j) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (B x j) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (B x i)) -
      ∑ k, e.structureCoeff i j k x • InfinitesimalGaugeAlgebra.toGaugeAlgebra (B x k) := by
  simp only [fieldStrength, PiLp.toLp_apply, map_sub, map_add, map_sum, map_smul, InfinitesimalGaugeAlgebra.toGaugeAlgebra_bracket]

theorem fieldStrength_gaugeTransform (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hg : IsSmoothUnitaryOn g U) (hx : x ∈ U)
    (i j : Fin 4) : fieldStrength e (gaugeTransform e g A) x i j = InfinitesimalGaugeAlgebra.adjointAction (g x) (fieldStrength e A x i j) := by
  have hU := he.isOpen
  have hA' := contDiffOn_gaugeTransform he hA hg
  have hG := differentiableAt_of_contDiffOn_of_isOpen hU hg.contDiffOn hx
  have hdG : ∀ k, DifferentiableAt ℝ (e.directionalDeriv k g) x := fun k => differentiableAt_of_contDiffOn_of_isOpen hU (contDiffOn_directionalDeriv he k hg.contDiffOn) hx
  have E1 : ∀ i j, InfinitesimalGaugeAlgebra.toGaugeAlgebra (e.directionalDeriv i (fun y => gaugeTransform e g A y j) x) * g x +
      InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransform e g A x j) * e.directionalDeriv i g x =
      e.directionalDeriv i g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x j) + g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (e.directionalDeriv i (fun y => A y j) x) -
        e.directionalDeriv i (e.directionalDeriv j g) x := by
    intro i j
    have hb : DifferentiableAt ℝ (fun y => gaugeTransform e g A y j) x := differentiableAt_of_contDiffOn_of_isOpen hU (contDiffOn_gaugePotential_apply hA' j) hx
    have ha : DifferentiableAt ℝ (fun y => A y j) x := differentiableAt_of_contDiffOn_of_isOpen hU (contDiffOn_gaugePotential_apply hA j) hx
    have hb' : DifferentiableAt ℝ (fun y => InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransform e g A y j)) x :=
      InfinitesimalGaugeAlgebra.toGaugeAlgebra.differentiableAt.comp x hb
    have ha' : DifferentiableAt ℝ (fun y => InfinitesimalGaugeAlgebra.toGaugeAlgebra (A y j)) x :=
      InfinitesimalGaugeAlgebra.toGaugeAlgebra.differentiableAt.comp x ha
    have hGa : DifferentiableAt ℝ (fun y => g y * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A y j)) x := hG.mul ha'
    have h := directionalDeriv_congr_of_eqOn (e := e) hU hx (f := fun y => InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransform e g A y j) * g y)
      (g := fun y => g y * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A y j) - e.directionalDeriv j g y) (fun y hy => toGaugeAlgebra_gaugeTransform_mul hU hg hy j) i
    rw [directionalDeriv_mul hb' hG, directionalDeriv_sub (f := fun y => g y * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A y j)) (g := e.directionalDeriv j g) hGa (hdG j),
      directionalDeriv_mul hG ha', directionalDeriv_continuousLinearMap InfinitesimalGaugeAlgebra.toGaugeAlgebra hb, directionalDeriv_continuousLinearMap InfinitesimalGaugeAlgebra.toGaugeAlgebra ha] at h
    rw [h]
  have E6 : (∑ k, e.structureCoeff i j k x • InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransform e g A x k)) * g x =
      g x * (∑ k, e.structureCoeff i j k x • InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x k)) - ∑ k, e.structureCoeff i j k x • e.directionalDeriv k g x := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, toGaugeAlgebra_gaugeTransform_mul hU hg hx k, mul_smul_comm, smul_sub]
  have key := curvature_mul_eq_mul_curvature_of_relations _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (E1 i j) (E1 j i) (toGaugeAlgebra_gaugeTransform_mul hU hg hx i)
    (toGaugeAlgebra_gaugeTransform_mul hU hg hx j) (directionalDeriv_sub_swap_eq_sum_structureCoeff he hg.contDiffOn hx i j) E6
  rw [← toGaugeAlgebra_fieldStrength, ← toGaugeAlgebra_fieldStrength] at key
  apply InfinitesimalGaugeAlgebra.toGaugeAlgebra_injective
  rw [InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction, ← key, mul_assoc, Unitary.mul_star_self_of_mem (hg.mem_unitary x hx), mul_one]

theorem directionalDeriv_adjointAction_add_bracket (he : e.IsSmoothOn U) (hg : IsSmoothUnitaryOn g U) (hx : x ∈ U) (i : Fin 4) (ζ : InfinitesimalGaugeAlgebra r s) :
    e.directionalDeriv i (fun y => InfinitesimalGaugeAlgebra.adjointAction (g y)) x ζ + InfinitesimalGaugeAlgebra.bracket (gaugeTransform e g A x i) (InfinitesimalGaugeAlgebra.adjointAction (g x) ζ) =
      InfinitesimalGaugeAlgebra.adjointAction (g x) (InfinitesimalGaugeAlgebra.bracket (A x i) ζ) := by
  have hU := he.isOpen
  have hG := differentiableAt_of_contDiffOn_of_isOpen hU hg.contDiffOn hx
  have hdAd : e.directionalDeriv i (fun y => InfinitesimalGaugeAlgebra.adjointAction (g y)) x = fderiv ℝ InfinitesimalGaugeAlgebra.adjointAction (g x) (e.directionalDeriv i g x) := by
    simp only [Frame.directionalDeriv]
    rw [show (fun y => InfinitesimalGaugeAlgebra.adjointAction (g y)) = InfinitesimalGaugeAlgebra.adjointAction ∘ g from rfl,
      fderiv_comp x (InfinitesimalGaugeAlgebra.contDiff_adjointAction.differentiable (by simp) _) hG]
    rfl
  rw [hdAd, GaugeAlgebraBracketFormulas.fderiv_adjointAction_apply]
  apply InfinitesimalGaugeAlgebra.toGaugeAlgebra_injective
  have hsk : star (e.directionalDeriv i g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra ζ * star (g x) + g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra ζ * star (e.directionalDeriv i g x)) =
      -(e.directionalDeriv i g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra ζ * star (g x) + g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra ζ * star (e.directionalDeriv i g x)) := by
    simp only [star_add, star_mul, star_star, InfinitesimalGaugeAlgebra.star_toGaugeAlgebra]; noncomm_ring
  rw [map_add, InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg hsk]
  simp only [InfinitesimalGaugeAlgebra.toGaugeAlgebra_bracket, InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction]
  have e1 : InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransform e g A x i) * (g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra ζ * star (g x)) =
      InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransform e g A x i) * g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra ζ * star (g x) := by noncomm_ring
  have e2 : g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra ζ * star (g x) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransform e g A x i) =
      g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra ζ * (star (g x) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransform e g A x i)) := by noncomm_ring
  rw [e1, e2, toGaugeAlgebra_gaugeTransform_mul hU hg hx i, star_mul_toGaugeAlgebra_gaugeTransform hU hg hx i]
  noncomm_ring

theorem contDiffOn_adjointConnection (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (adjointConnection A) U :=
  contDiffOn_pi.2 fun i => InfinitesimalGaugeAlgebra.bracket.contDiff.comp_contDiffOn (contDiffOn_gaugePotential_apply hA i)

theorem contDiffOn_iteratedCovariantDerivAlong {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {Γ : Connection W}
    (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) {u : RealFourSpace → W} (hu : ContDiffOn ℝ ∞ u U) :
    ∀ I, ContDiffOn ℝ ∞ (iteratedCovariantDerivAlong e Γ I u) U
  | [] => hu
  | i :: I => (contDiffOn_directionalDeriv he i (contDiffOn_iteratedCovariantDerivAlong he hΓ hu I)).add
      ((contDiffOn_pi.1 hΓ i).clm_apply (contDiffOn_iteratedCovariantDerivAlong he hΓ hu I))

theorem iteratedCovariantDerivAlong_adjointAction (he : e.IsSmoothOn U) (hA : ContDiffOn ℝ ∞ A U) (hg : IsSmoothUnitaryOn g U) (u : RealFourSpace → InfinitesimalGaugeAlgebra r s)
    (hu : ContDiffOn ℝ ∞ u U) : ∀ (I : List (Fin 4)), ∀ x ∈ U,
    iteratedCovariantDerivAlong e (adjointConnection (gaugeTransform e g A)) I (fun y => InfinitesimalGaugeAlgebra.adjointAction (g y) (u y)) x =
      InfinitesimalGaugeAlgebra.adjointAction (g x) (iteratedCovariantDerivAlong e (adjointConnection A) I u x)
  | [], x, hx => rfl
  | i :: I, x, hx => by
    have ih := iteratedCovariantDerivAlong_adjointAction he hA hg u hu I
    have hv := contDiffOn_iteratedCovariantDerivAlong he (contDiffOn_adjointConnection hA) hu I
    have hL : DifferentiableAt ℝ (fun y => InfinitesimalGaugeAlgebra.adjointAction (g y)) x :=
      differentiableAt_of_contDiffOn_of_isOpen he.isOpen (InfinitesimalGaugeAlgebra.contDiff_adjointAction.comp_contDiffOn hg.contDiffOn) hx
    show e.directionalDeriv i (iteratedCovariantDerivAlong e (adjointConnection (gaugeTransform e g A)) I (fun y => InfinitesimalGaugeAlgebra.adjointAction (g y) (u y))) x +
        adjointConnection (gaugeTransform e g A) x i (iteratedCovariantDerivAlong e (adjointConnection (gaugeTransform e g A)) I (fun y => InfinitesimalGaugeAlgebra.adjointAction (g y) (u y)) x) =
      InfinitesimalGaugeAlgebra.adjointAction (g x) (e.directionalDeriv i (iteratedCovariantDerivAlong e (adjointConnection A) I u) x + adjointConnection A x i (iteratedCovariantDerivAlong e (adjointConnection A) I u x))
    rw [directionalDeriv_congr_of_eqOn he.isOpen hx (fun y hy => ih y hy) i, ih x hx,
      directionalDeriv_continuousLinearMap_apply hL (differentiableAt_of_contDiffOn_of_isOpen he.isOpen hv hx) i]
    simp only [adjointConnection, map_add]
    rw [← directionalDeriv_adjointAction_add_bracket he hg hx i]
    abel

end GaugeTransformCovariance
end MonopoleEquations
