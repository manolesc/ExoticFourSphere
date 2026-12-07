import MonopoleEquations.SectionSpacesAndFibreAlgebras.ModuliDegreeProperties
import MonopoleEquations.SectionSpacesAndFibreAlgebras.IrreducibleStabilizerDerivative
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeActionRealization
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem gaugePart_fibreAlgebraCovariantDeriv (H : IrreducibleStabilizer.MkProjectionsEq r s V) {Lg : FibreAlgebra r s V →L[ℝ] GaugeAmbientAlgebra r s} (hLg : ∀ w, Lg w = w.gaugePart)
    (e : Frame) (A : GaugePotential r s) {f : RealFourSpace → FibreAlgebra r s V} {U : Set RealFourSpace} (hU : IsOpen U)
    {x : RealFourSpace} (hx : x ∈ U) (hf : DifferentiableAt ℝ f x) {g0 : RealFourSpace → GaugeAmbientAlgebra r s}
    (hfg : ∀ y ∈ U, (f y).gaugePart = g0 y) (i : Fin 4) :
    ((P.fibreAlgebraCovariantDeriv e A f x) i).gaugePart = e.directionalDeriv i g0 x + (InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) * g0 x - g0 x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i)) := by
  have mul_g : ∀ w w' : FibreAlgebra r s V, (w.mul w').gaugePart = w.gaugePart * w'.gaugePart := fun w w' => (H _ _ _ _).1
  have key : Lg (e.directionalDeriv i f x) = e.directionalDeriv i g0 x := by
    rw [← Frame.directionalDeriv_continuousLinearMap Lg hf i, Frame.directionalDeriv_congr (show (fun y => Lg (f y)) =ᶠ[𝓝 x] g0 from
      eventually_of_mem (hU.mem_nhds hx) fun y hy => by show Lg (f y) = g0 y; rw [hLg]; exact hfg y hy) i]
  rw [← hLg]
  show Lg (e.directionalDeriv i f x + ((FibreAlgebra.mk _ _ _ _ : FibreAlgebra r s V).mul (f x) - (f x).mul (FibreAlgebra.mk _ _ _ _))) = _
  rw [map_add, map_sub, key, hLg, hLg, mul_g, mul_g, (H _ _ _ _).1, hfg x hx]

theorem negDerivMulStar_fst (τ : CotangentTensor (FibreAlgebra r s V)) (w : FibreAlgebra r s V) (i : Fin 4) :
    (FibreAlgebra.negDerivMulStar τ w).fst i = -InfinitesimalGaugeAlgebra.ofGaugeAlgebra ((τ i).gaugePart * star w.gaugePart) := rfl

theorem isTrivial_of_forall_gaugeAction_eq_self (hC : HasSmoothSectionCalculus) (hCen : UnitaryCentreAndAdjointKernel) (H : IrreducibleStabilizer.MkProjectionsEq r s V)
    {Lg : FibreAlgebra r s V →L[ℝ] GaugeAmbientAlgebra r s} (hLg : ∀ w, Lg w = w.gaugePart) (hK : B.configCocycle.IsOrthogonalCocycle)
    {𝒟 : DeformationPath B} {𝒮 : B.ScaledSystem} (hG : 𝒟.IsGeometric 𝒮) (t : ℝ) (w : B.fibreAlgebraCocycle.smoothSections) (hw : w ∈ 𝒮.gaugeGroup)
    (hfix : ∀ u, 𝒮.gaugeAction t w u = u) : 𝒮.ActsTrivially w := by
  obtain ⟨g, hg, hwg⟩ := (hG.mem_gaugeGroup_iff w).1 hw
  have hb0 : 𝒮.derivCoupling (𝒮.covDeriv t w) w = 0 := by
    have := hfix 0
    rw [ScaledGaugeSystem.gaugeAction, map_zero, zero_add] at this
    exact this
  have hρ : ∀ u, 𝒮.configRep w u = u := fun u => by
    have := hfix u
    rw [ScaledGaugeSystem.gaugeAction, hb0, add_zero] at this
    exact this
  have hpt : ∀ a, ∀ x ∈ 𝒜.chartTarget a, InfinitesimalGaugeAlgebra.adjointAction (g a x) = 1 ∧ P.groupAction (g a x) = 1 := by
    intro a x hx
    have hval : ∀ v : ConfigurationFibre r s V, (P.gaugeToFibreAlgebra (g a x)).actOnConfig v = v := fun v => by
      obtain ⟨u, hu⟩ := IrreducibleStabilizer.exists_smoothSection_apply_eq hC (𝒟.metric t).frameGeometry hK a hx v
      have := congrArg (fun z : B.configCocycle.smoothSections => z.1 a x) (hρ u)
      rw [hG.configRep_apply w u a x hx, hwg a x hx, hu] at this
      exact this
    constructor
    · refine ContinuousLinearMap.ext fun ξ0 => ?_
      have := congrArg (fun z : ConfigurationFibre r s V => z.fst 0)
        (hval (WithLp.toLp 2 (WithLp.toLp 2 (fun _ => ξ0), 0)))
      simpa [FibreAlgebra.actOnConfig, IrreducibleStabilizer.gaugeToFibreAlgebra_adjointPart H, cotangentTensorMap_one_apply] using this
    · refine ContinuousLinearMap.ext fun v₀ => ?_
      have := congrArg (fun z : ConfigurationFibre r s V => z.snd) (hval (WithLp.toLp 2 (0, v₀)))
      simpa [FibreAlgebra.actOnConfig, IrreducibleStabilizer.gaugeToFibreAlgebra_positivePart H] using this
  have hpt' : ∀ a, ∀ x ∈ 𝒜.chartTarget a, P.groupAction (g a x) = 1 ∧ InfinitesimalGaugeAlgebra.adjointAction (g a x) = 1 ∧
      ∀ h, g a x * h = h * g a x := fun a x hx =>
    ⟨(hpt a x hx).2, (hpt a x hx).1, (hCen r s _ (hg.mem_unitary a x hx)).2.1 (hpt a x hx).1⟩
  have hfg : ∀ a, ∀ y ∈ 𝒜.chartTarget a, (w.1 a y).gaugePart = g a y := fun a y hy => by
    rw [hwg a y hy, IrreducibleStabilizer.gaugeToFibreAlgebra_gaugePart H]
  have hd : ∀ a, ∀ x ∈ 𝒜.chartTarget a, fderiv ℝ (g a) x = 0 := fun a x hx => by
    have hdiff : DifferentiableAt ℝ (w.1 a) x := ((𝒟.metric t).frame_isSmoothOn a).differentiableAt (w.2.1.1 a) hx
    refine IrreducibleStabilizer.fderiv_eq_zero_of_directionalDeriv_mul_star_eq_zero ((𝒟.metric t).frame a) ((𝒟.metric t).frame_isSmoothOn a) (hg.smooth a) (hg.mem_unitary a) hx
      fun i => ?_
    have h0 := congrArg (fun z : B.configCocycle.smoothSections => (z.1 a x).fst i) hb0
    simp only at h0
    rw [hG.derivCoupling_apply _ w a x hx, hG.covDeriv_apply t w a x hx, negDerivMulStar_fst,
      gaugePart_fibreAlgebraCovariantDeriv H hLg _ _ (IrreducibleStabilizer.isOpen_chartTarget a) hx hdiff (hfg a) i, (hpt' a x hx).2.2, sub_self,
      add_zero, hfg a x hx] at h0
    have h1 : (0 : B.configCocycle.smoothSections).1 a x = 0 := rfl
    rw [h1] at h0
    simpa using h0
  refine ⟨fun t' u' => ?_, fun y => ?_, fun ξ => ?_⟩
  · refine IrreducibleStabilizer.smoothSections_ext fun a x hx => ?_
    have hdiff : DifferentiableAt ℝ (w.1 a) x := ((𝒟.metric t).frame_isSmoothOn a).differentiableAt (w.2.1.1 a) hx
    show (𝒮.configRep w u').1 a x + (𝒮.derivCoupling (𝒮.covDeriv t' w) w).1 a x = u'.1 a x
    rw [hG.configRep_apply w u' a x hx, hG.derivCoupling_apply _ w a x hx, hG.covDeriv_apply t' w a x hx,
      IrreducibleStabilizer.negDerivMulStar_covDeriv_eq_zero_of_fderiv_eq_zero H hLg P _ _ (IrreducibleStabilizer.isOpen_chartTarget a) hx hdiff (hfg a) (hd a x hx)
        (hpt' a x hx).2.2, add_zero, hwg a x hx,
      IrreducibleStabilizer.actOnConfig_gaugeToFibreAlgebra_eq_self H P (hpt' a x hx).2.1 (hpt' a x hx).1]
  · refine IrreducibleStabilizer.smoothSections_ext fun a x hx => ?_
    rw [hG.equationRep_apply w y a x hx, hwg a x hx, IrreducibleStabilizer.actOnEquation_gaugeToFibreAlgebra_eq_self H P (hpt' a x hx).2.1 (hpt' a x hx).1]
  · refine IrreducibleStabilizer.smoothSections_ext fun a x hx => ?_
    rw [hG.adjointRep_apply w ξ a x hx, hwg a x hx, IrreducibleStabilizer.gaugeToFibreAlgebra_adjointPart H, (hpt' a x hx).2.1,
      ContinuousLinearMap.one_apply]

end GaugeActionRealization
end MonopoleEquations
