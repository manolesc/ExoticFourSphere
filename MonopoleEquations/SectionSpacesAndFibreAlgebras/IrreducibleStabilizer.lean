import MonopoleEquations.SectionSpacesAndFibreAlgebras.IrreducibleStabilizerDerivative
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace IrreducibleStabilizer
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem ker_of_ad_eq_one_of_act_eq_one (hP : P.IsQuaternionicUnitary) (hT : TransitionGroupoidLaws) (hCen : UnitaryCentreAndAdjointKernel) {g : GaugeAmbientAlgebra r s}
    (hu : g ∈ unitary (GaugeAmbientAlgebra r s)) (hAd : InfinitesimalGaugeAlgebra.adjointAction g = 1) (hact : P.groupAction g = 1) :
    P.IsIneffectiveCentral ((1, 1, g) : SpinGaugeMonoid r s) := by
  have hc := (hCen r s g hu).2.1 hAd
  have h1 := (hT.isIneffectiveCentral_group hP).1
  refine ⟨?_, ?_, h1.2.2.1, ?_, ?_⟩
  · exact Unitary.mem_iff.2 ⟨Prod.ext (by simp) (Prod.ext (by simp) (by simpa using Unitary.star_mul_self_of_mem hu)),
      Prod.ext (by simp) (Prod.ext (by simp) (by simpa using Unitary.mul_star_self_of_mem hu))⟩
  · intro k
    exact Prod.ext (by simp) (Prod.ext (by simp) (by simpa using hc k.2.2))
  · show P.quaternionMul 1 * P.groupAction g = 1
    rw [hP.quaternionMul_one, hact, one_mul]
  · show P.quaternionMul 1 * P.groupAction g = 1
    rw [hP.quaternionMul_one, hact, one_mul]

theorem act_eq_one_and_commute_of_ker (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hk : P.IsIneffectiveCentral ((1, 1, g) : SpinGaugeMonoid r s)) :
    P.groupAction g = 1 ∧ ∀ h, g * h = h * g := by
  refine ⟨?_, fun h => ?_⟩
  · have := hk.2.2.2.1
    change P.quaternionMul 1 * P.groupAction g = 1 at this
    rwa [hP.quaternionMul_one, one_mul] at this
  · have := congrArg (fun z : SpinGaugeMonoid r s => z.2.2) (hk.2.1 (1, 1, h))
    simpa using this
end IrreducibleStabilizer

theorem geometricIrreducibleIff_holds [Fact GeometricSystemCorrespondence] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] [Fact HasSmoothSectionCalculus] [Fact UnitaryCentreAndAdjointKernel]
    [Fact TransitionGroupoidLaws] : GeometricIrreducibleIff := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 𝒮 hG t u
  obtain ⟨kX, kY, kL, kA, kT, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  obtain ⟨-, -, hgs, hact, -, -, hpt⟩ := (Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V P hP B 𝒟 𝒮 hG t
  obtain ⟨-, -, -, -, -, -, -, ⟨Lg, hLg⟩, -, -, -, -, -, -, hpr, -, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  have H : IrreducibleStabilizer.MkProjectionsEq r s V := hpr
  obtain ⟨hC⟩ := (inferInstance : Fact HasSmoothSectionCalculus)
  obtain ⟨hCen⟩ := (inferInstance : Fact UnitaryCentreAndAdjointKernel)
  obtain ⟨hT⟩ := (inferInstance : Fact TransitionGroupoidLaws)
  have hinj : Function.Injective (𝒮.infinitesimalAction t u) ↔ (∀ ξ ∈ B.adjointCocycle.smoothSections, (∀ a, ∀ x ∈ 𝒜.chartTarget a,
      P.infinitesimalGaugeAction ((𝒟.metric t).frame a) ((𝒟.configuration t u.1).potential a) ((𝒟.configuration t u.1).matterField a) (ξ a) x = 0) → ξ = 0) := by
    constructor
    · intro hi ξ hξ h0
      have h0' : 𝒮.infinitesimalAction t u ⟨ξ, hξ⟩ = 0 := IrreducibleStabilizer.smoothSections_ext fun a x hx => by
        rw [(hpt u a x hx).2.2 ⟨ξ, hξ⟩]; exact h0 a x hx
      exact congrArg Subtype.val ((injective_iff_map_eq_zero _).1 hi _ h0')
    · intro h'
      refine (injective_iff_map_eq_zero _).2 fun ξ hξ0 => Subtype.ext (h' ξ.1 ξ.2 fun a x hx => ?_)
      rw [← (hpt u a x hx).2.2 ξ, hξ0]; rfl
  refine and_congr hinj ⟨fun h => ?_, fun h => ?_⟩
  · intro g hg hAeq hΦeq
    obtain ⟨w, hw, hwg⟩ := hgs g hg
    have hfix : 𝒮.gaugeAction t w u = u := by
      obtain ⟨h1, h2⟩ := hact g w hg hwg u
      refine IrreducibleStabilizer.smoothSections_ext fun a x hx => IrreducibleStabilizer.withLp_prod_ext ?_ ?_
      · have e1 : 𝒟.referencePotential t a x + ((𝒮.gaugeAction t w u).1 a x).fst = 𝒟.referencePotential t a x + (u.1 a x).fst :=
          (h1 a hx).trans (hAeq a hx).symm
        exact add_left_cancel e1
      · exact (h2 a hx).trans (hΦeq a hx).symm
    obtain ⟨-, hY, hL⟩ := h w hw hfix
    intro a x hx
    have hAd : InfinitesimalGaugeAlgebra.adjointAction (g a x) = 1 := by
      refine ContinuousLinearMap.ext fun ξ0 => ?_
      obtain ⟨ξ, hξ⟩ := IrreducibleStabilizer.exists_smoothSection_apply_eq hC (𝒟.metric t).frameGeometry kL a hx ξ0
      have := congrArg (fun z : B.adjointCocycle.smoothSections => z.1 a x) (hL ξ)
      rw [hG.adjointRep_apply w ξ a x hx, hwg a x hx, IrreducibleStabilizer.gaugeToFibreAlgebra_adjointPart H, hξ] at this
      simpa using this
    have hact1 : P.groupAction (g a x) = 1 := by
      refine ContinuousLinearMap.ext fun v₀ => ?_
      obtain ⟨y, hy⟩ := IrreducibleStabilizer.exists_smoothSection_apply_eq hC (𝒟.metric t).frameGeometry kY a hx (WithLp.toLp 2 (0, v₀) : EquationFibre r s V)
      have := congrArg (fun z : B.equationCocycle.smoothSections => (z.1 a x).snd) (hY y)
      rw [hG.equationRep_apply w y a x hx, hwg a x hx, IrreducibleStabilizer.actOnEquation_gaugeToFibreAlgebra_snd H, hy] at this
      simpa using this
    exact IrreducibleStabilizer.ker_of_ad_eq_one_of_act_eq_one hP hT hCen (hg.mem_unitary a x hx) hAd hact1
  · intro w hw hfix
    obtain ⟨g, hg, hwg⟩ := (hG.mem_gaugeGroup_iff w).1 hw
    obtain ⟨h1, h2⟩ := hact g w hg hwg u
    rw [hfix] at h1 h2
    have hK := h g hg h1 h2
    have hpt' : ∀ a, ∀ x ∈ 𝒜.chartTarget a, P.groupAction (g a x) = 1 ∧ InfinitesimalGaugeAlgebra.adjointAction (g a x) = 1 ∧
        ∀ h, g a x * h = h * g a x := fun a x hx => by
      obtain ⟨hact1, hc⟩ := IrreducibleStabilizer.act_eq_one_and_commute_of_ker hP (hK a x hx)
      exact ⟨hact1, (hCen r s _ (hg.mem_unitary a x hx)).2.2 hc, hc⟩
    have hd : ∀ a, ∀ x ∈ 𝒜.chartTarget a, fderiv ℝ (g a) x = 0 := fun a x hx => by
      refine IrreducibleStabilizer.fderiv_eq_zero_of_directionalDeriv_mul_star_eq_zero ((𝒟.metric t).frame a) ((𝒟.metric t).frame_isSmoothOn a) (hg.smooth a) (hg.mem_unitary a) hx
        fun i => ?_
      have e1 : (𝒟.configuration t u.1).potential a x i = InfinitesimalGaugeAlgebra.adjointAction (g a x) ((𝒟.configuration t u.1).potential a x i) -
          InfinitesimalGaugeAlgebra.ofGaugeAlgebra (((𝒟.metric t).frame a).directionalDeriv i (g a) x * star (g a x)) := congrArg (fun z => z i) (h1 a hx)
      rw [(hpt' a x hx).2.1, ContinuousLinearMap.one_apply] at e1
      exact sub_eq_self.1 e1.symm
    refine ⟨fun t' u' => ?_, fun y => ?_, fun ξ => ?_⟩
    · refine IrreducibleStabilizer.smoothSections_ext fun a x hx => ?_
      have hdiff : DifferentiableAt ℝ (w.1 a) x := ((𝒟.metric t).frame_isSmoothOn a).differentiableAt (w.2.1.1 a) hx
      have hfg : ∀ y ∈ 𝒜.chartTarget a, (w.1 a y).gaugePart = g a y := fun y hy => by
        rw [hwg a y hy, IrreducibleStabilizer.gaugeToFibreAlgebra_gaugePart H]
      show (𝒮.configRep w u').1 a x + (𝒮.derivCoupling (𝒮.covDeriv t' w) w).1 a x = u'.1 a x
      rw [hG.configRep_apply w u' a x hx, hG.derivCoupling_apply _ w a x hx, hG.covDeriv_apply t' w a x hx,
        IrreducibleStabilizer.negDerivMulStar_covDeriv_eq_zero_of_fderiv_eq_zero H hLg P _ _ (IrreducibleStabilizer.isOpen_chartTarget a) hx hdiff hfg (hd a x hx)
          (hpt' a x hx).2.2, add_zero, hwg a x hx,
        IrreducibleStabilizer.actOnConfig_gaugeToFibreAlgebra_eq_self H P (hpt' a x hx).2.1 (hpt' a x hx).1]
    · refine IrreducibleStabilizer.smoothSections_ext fun a x hx => ?_
      rw [hG.equationRep_apply w y a x hx, hwg a x hx, IrreducibleStabilizer.actOnEquation_gaugeToFibreAlgebra_eq_self H P (hpt' a x hx).2.1 (hpt' a x hx).1]
    · refine IrreducibleStabilizer.smoothSections_ext fun a x hx => ?_
      rw [hG.adjointRep_apply w ξ a x hx, hwg a x hx, IrreducibleStabilizer.gaugeToFibreAlgebra_adjointPart H, (hpt' a x hx).2.1,
        ContinuousLinearMap.one_apply]

instance instFactGeometryIrreducible
    [Fact GeometricSystemCorrespondence] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] [Fact HasSmoothSectionCalculus] [Fact UnitaryCentreAndAdjointKernel] [Fact TransitionGroupoidLaws] :
    Fact GeometricIrreducibleIff := ⟨geometricIrreducibleIff_holds⟩
end MonopoleEquations
