import MonopoleEquations.SectionSpacesAndFibreAlgebras.ModuliDegreeProperties
import MonopoleEquations.SectionSpacesAndFibreAlgebras.IrreducibleStabilizerFibreAlgebra
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeActionRealization
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem mem_gaugeGroup_of_isGeometric {𝒟 𝒟' : DeformationPath B} {𝒮 𝒮' : B.ScaledSystem} (hG : 𝒟.IsGeometric 𝒮) (hG' : 𝒟'.IsGeometric 𝒮') :
    ∀ g ∈ 𝒮.gaugeGroup, g ∈ 𝒮'.gaugeGroup := fun g hg => (hG'.mem_gaugeGroup_iff g).2 ((hG.mem_gaugeGroup_iff g).1 hg)

theorem equationAction_eq_of_isGeometric {𝒟 𝒟' : DeformationPath B} {𝒮 𝒮' : B.ScaledSystem} (hG : 𝒟.IsGeometric 𝒮) (hG' : 𝒟'.IsGeometric 𝒮') :
    ∀ g y, 𝒮'.equationRep g y = 𝒮.equationRep g y := fun g y =>
  IrreducibleStabilizer.smoothSections_ext fun a x hx => by rw [hG'.equationRep_apply g y a x hx, hG.equationRep_apply g y a x hx]

theorem gaugeTransform_congr_of_eq {e e' : Frame} {g : RealFourSpace → GaugeAmbientAlgebra r s} {A A' : GaugePotential r s} {x : RealFourSpace} (he : e x = e' x)
    (hA : A x = A' x) : gaugeTransform e g A x = gaugeTransform e' g A' x := by
  simp only [gaugeTransform, Frame.directionalDeriv, Frame.basisVector, he, hA]

theorem action_add_section_eq_of_eqOnTargets (hD : GeometricSystemCorrespondence) (hP : P.IsQuaternionicUnitary) {𝒟 𝒟' : DeformationPath B} {𝒮 𝒮' : B.ScaledSystem}
    (hG : 𝒟.IsGeometric 𝒮) (hG' : 𝒟'.IsGeometric 𝒮') (t t' : ℝ) (u₀ : B.configCocycle.smoothSections)
    (he : 𝒜.EqOnTargets (𝒟.metric t).frame (𝒟'.metric t').frame)
    (hu₀ : ∀ a, ∀ x ∈ 𝒜.chartTarget a, (u₀.1 a x).fst = 𝒟.referencePotential t a x - 𝒟'.referencePotential t' a x ∧ (u₀.1 a x).snd = 0) :
    ∀ w ∈ 𝒮.gaugeGroup, ∀ u, 𝒮'.gaugeAction t' w (u + u₀) = 𝒮.gaugeAction t w u + u₀ := by
  intro w hw u
  obtain ⟨g, hg, hwg⟩ := (hG.mem_gaugeGroup_iff w).1 hw
  obtain ⟨-, -, -, hact, -⟩ := hD X 𝒜 r s V P hP B 𝒟 𝒮 hG t
  obtain ⟨-, -, -, hact', -⟩ := hD X 𝒜 r s V P hP B 𝒟' 𝒮' hG' t'
  obtain ⟨h1, h2⟩ := hact g w hg hwg u
  obtain ⟨h1', h2'⟩ := hact' g w hg hwg (u + u₀)
  refine IrreducibleStabilizer.smoothSections_ext fun a x hx => IrreducibleStabilizer.withLp_prod_ext ?_ ?_
  · have e1 : 𝒟'.referencePotential t' a x + ((𝒮'.gaugeAction t' w (u + u₀)).1 a x).fst =
        gaugeTransform ((𝒟'.metric t').frame a) (g a) ((𝒟'.configuration t' (u + u₀).1).potential a) x := h1' a hx
    have e2 : 𝒟.referencePotential t a x + ((𝒮.gaugeAction t w u).1 a x).fst =
        gaugeTransform ((𝒟.metric t).frame a) (g a) ((𝒟.configuration t u.1).potential a) x := h1 a hx
    have e3 : gaugeTransform ((𝒟'.metric t').frame a) (g a) ((𝒟'.configuration t' (u + u₀).1).potential a) x =
        gaugeTransform ((𝒟.metric t).frame a) (g a) ((𝒟.configuration t u.1).potential a) x := by
      refine gaugeTransform_congr_of_eq (he a hx).symm ?_
      show 𝒟'.referencePotential t' a x + ((u + u₀).1 a x).fst = 𝒟.referencePotential t a x + (u.1 a x).fst
      have : (u + u₀).1 a x = u.1 a x + u₀.1 a x := rfl
      rw [this, WithLp.add_fst, (hu₀ a x hx).1]
      abel
    show ((𝒮'.gaugeAction t' w (u + u₀)).1 a x).fst = ((𝒮.gaugeAction t w u).1 a x + u₀.1 a x).fst
    rw [WithLp.add_fst, (hu₀ a x hx).1]
    have := e1.trans (e3.trans e2.symm)
    linear_combination (norm := abel) this
  · have e1 : ((𝒮'.gaugeAction t' w (u + u₀)).1 a x).snd = P.groupAction (g a x) (((u + u₀).1 a x).snd) := h2' a hx
    have e2 : ((𝒮.gaugeAction t w u).1 a x).snd = P.groupAction (g a x) ((u.1 a x).snd) := h2 a hx
    show ((𝒮'.gaugeAction t' w (u + u₀)).1 a x).snd = ((𝒮.gaugeAction t w u).1 a x + u₀.1 a x).snd
    have : ((u + u₀).1 a x) = u.1 a x + u₀.1 a x := rfl
    rw [WithLp.add_snd, (hu₀ a x hx).2, add_zero, e1, e2, this, WithLp.add_snd, (hu₀ a x hx).2,
      add_zero]

end GaugeActionRealization
end MonopoleEquations
