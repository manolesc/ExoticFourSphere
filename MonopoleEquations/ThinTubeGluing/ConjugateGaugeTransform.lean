import MonopoleEquations.ThinTubeGluing.TubeJetNormBounds
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeZeroLocalization

theorem fieldGaugeTransform_congr_field (e : Frame) (g : RealFourSpace → GaugeAmbientAlgebra 2 2) {c c' : RealFourSpace → FieldSpace} {x : RealFourSpace} (h : c x = c' x) :
    fieldGaugeTransform e g c x = fieldGaugeTransform e g c' x := by
  unfold fieldGaugeTransform gaugeTransform potentialPart
  rw [h]

theorem fieldGaugeTransform_congr_gauge (e : Frame) {g g' : RealFourSpace → GaugeAmbientAlgebra 2 2} (c : RealFourSpace → FieldSpace) {x : RealFourSpace} (h : g =ᶠ[𝓝 x] g') :
    fieldGaugeTransform e g c x = fieldGaugeTransform e g' c x := by
  unfold fieldGaugeTransform gaugeTransform Frame.directionalDeriv
  rw [h.fderiv_eq, h.eq_of_nhds]

def starRealCLM : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2 := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c a => by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · change star (c • a.1 i) = c • star (a.1 i)
        ext <;> simp
      · change star (c • a.2 i) = c • star (a.2 i)
        apply Complex.ext <;> simp }

theorem isSmoothUnitaryOn_star {U : Set RealFourSpace} {H : RealFourSpace → GaugeAmbientAlgebra 2 2} (hH : IsSmoothUnitaryOn H U) : IsSmoothUnitaryOn (fun x => star (H x)) U where
  contDiffOn := starRealCLM.contDiff.comp_contDiffOn hH.contDiffOn
  mem_unitary := fun x hx => Unitary.star_mem (hH.mem_unitary x hx)

theorem orthonormalFrame_isSmoothOn_tube (hC : CoverCoordinateDeckProperties) (ρ : ℝ) : branchedCoverMetric.orthonormalFrame.IsSmoothOn (tube ρ) :=
  ⟨isOpen_tube hC ρ, hC.1.contDiffOn.mono (subset_univ _), fun y _ => hC.1.isInvertible y trivial⟩

theorem fieldGaugeTransform_star_eqOn_of_factor (hO : DeformationOperatorCalculus) (hC : CoverCoordinateDeckProperties) {ρ : ℝ} {L : DeckLattice} {N : RealFourSpace → MatterSpace → EquationSpace} (hbg : IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame N)
    {f f₁ : RealFourSpace → FieldSpace} (hf : ContDiffOn ℝ ∞ f (tube ρ)) {gp H H' : RealFourSpace → GaugeAmbientAlgebra 2 2} {γ : GaugeAmbientAlgebra 2 2} (hγ : γ ∈ ineffectiveKernel)
    (hgp : IsSmoothUnitaryOn gp (tube ρ)) (hH : IsSmoothUnitaryOn H (tube ρ)) (hH' : IsSmoothUnitaryOn H' (tube ρ))
    (hpg : ∀ x ∈ tube ρ, gp x = γ * H x * star (H' x)) (hf₁ : EqOn f₁ (fieldGaugeTransform branchedCoverMetric.orthonormalFrame gp f) (tube ρ)) :
    EqOn (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) f₁) (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H' x)) f) (tube ρ) := by
  intro x hx
  have hP := hO.2 branchedCoverMetric.orthonormalFrame (tube ρ) N f (orthonormalFrame_isSmoothOn_tube hC ρ) hbg.contDiffOn_rhs hf hbg.map_groupAction
  have hG := hP.2.2.2.2.2 gp hgp
  have hcomp := hG.2.2.2.1 (fun x => star (H x)) (isSmoothUnitaryOn_star hH)
  have hG' := hP.2.2.2.2.2 (fun x => star (H' x)) (isSmoothUnitaryOn_star hH')
  have hgam := (hG'.2.2.2.2.1 γ hγ).1
  have hcomm : ∀ g, γ * g = g * γ := (hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 γ hγ).2.1
  have hloc : (fun y => star (H y) * gp y) =ᶠ[𝓝 x] (fun y => γ * star (H' y)) := by
    filter_upwards [(isOpen_tube hC ρ).mem_nhds hx] with y hy
    rw [hpg y hy, hcomm (H y)]
    calc star (H y) * (H y * γ * star (H' y)) = (star (H y) * H y) * γ * star (H' y) := by
          simp only [mul_assoc]
      _ = γ * star (H' y) := by rw [Unitary.star_mul_self_of_mem (hH.mem_unitary y hy), one_mul]
  rw [fieldGaugeTransform_congr_field _ _ (hf₁ hx), hcomp hx, fieldGaugeTransform_congr_gauge _ _ hloc]
  exact hgam hx

end TubeZeroLocalization
end MonopoleEquations
