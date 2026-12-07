import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothLocalConvergenceGaugeTransform
import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientedExtensionRealization
import MonopoleEquations.BubblingCompactness.LimitBundleStatements
open scoped ContDiff Topology Manifold
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SmoothLocalConvergenceCalculus
variable {r s : ℕ}

theorem gaugeTransform_eqOn_mul_star [Fact ConnectionTransitionCovariance] [Fact TransitionGroupoidLaws] {e : Frame} {O : Set RealFourSpace} (hO : IsOpen O)
    (he : e.IsSmoothOn O) {u g : RealFourSpace → GaugeAmbientAlgebra r s} (hu : IsSmoothUnitaryOn u O) (hg : IsSmoothUnitaryOn g O) (A : GaugePotential r s) :
    EqOn (gaugeTransform e u A) (gaugeTransform e (fun y => u y * star (g y)) (gaugeTransform e g A)) O := by
  intro y hy
  have hs : ContDiffOn ℝ ∞ (fun z => star (g z)) O :=
    (starCLM r s).contDiff.comp_contDiffOn hg.contDiffOn
  have hw : ContDiffOn ℝ ∞ (fun z => u z * star (g z)) O := hu.contDiffOn.mul hs
  have hwu : ∀ z ∈ O, u z * star (g z) ∈ unitary (GaugeAmbientAlgebra r s) := fun z hz =>
    mul_mem (hu.mem_unitary z hz) (Unitary.star_mem (hg.mem_unitary z hz))
  have hev : u =ᶠ[𝓝 y] fun z => u z * star (g z) * g z :=
    Filter.eventuallyEq_of_mem (hO.mem_nhds hy) fun z hz => by
      simp only [mul_assoc, Unitary.star_mul_self_of_mem (hg.mem_unitary z hz), mul_one]
  rw [gaugeTransform_congr_of_eventuallyEq hev]
  exact gaugeTransform_mul (U := O) he hw hwu hg.contDiffOn hg.mem_unitary A hy

theorem groupAction_eqOn_mul_star {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    (hP : P.IsQuaternionicUnitary) {O : Set RealFourSpace} {u g : RealFourSpace → GaugeAmbientAlgebra r s} (hg : ∀ y ∈ O, g y ∈ unitary (GaugeAmbientAlgebra r s))
    (Φ : RealFourSpace → V) :
    EqOn (fun y => P.groupAction (u y) (Φ y))
      (fun y => ContinuousLinearMap.id ℝ (V →L[ℝ] V) (P.groupAction (u y * star (g y))) (P.groupAction (g y) (Φ y))) O := by
  intro y hy
  simp only [ContinuousLinearMap.id_apply, ← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul, mul_assoc,
    Unitary.star_mul_self_of_mem (hg y hy), mul_one]

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {X : Type} [TopologicalSpace X]
  [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem hasSameSpinAndCocycleDefect_of_gaugeEquivalentOffFinite [Fact IsoOverProperties] (hP : P.IsQuaternionicUnitary) {B B' : LiftedPrincipalBundle P 𝒜} (h : GaugeEquivalentOffFinite B B') : HasSameSpinAndCocycleDefect B B' := by
  obtain ⟨hs, S, g, hg, hi⟩ := h
  have H := ((Fact.out : IsoOverProperties) X r s V P 𝒜 B B' B' hP).2.2.2.2.2.1
  exact H (↑S) g S.finite_toSet hs ⟨fun a => ⟨(hg a).1, (hg a).2⟩, hi⟩
end

theorem chartTargetOver_univ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (𝒜 : FiniteAtlas X) (a : Fin 𝒜.numCharts) :
    𝒜.chartTargetOver univ a = 𝒜.chartTarget a := by simp [FiniteAtlas.chartTargetOver]

theorem chartTargetOver_compl_empty {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (𝒜 : FiniteAtlas X) (a : Fin 𝒜.numCharts) :
    𝒜.chartTargetOver (↑(∅ : Finset X))ᶜ a = 𝒜.chartTarget a := by simp [FiniteAtlas.chartTargetOver]

end SmoothLocalConvergenceCalculus
end MonopoleEquations
