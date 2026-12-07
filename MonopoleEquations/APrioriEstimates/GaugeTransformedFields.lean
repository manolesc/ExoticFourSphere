import MonopoleEquations.APrioriEstimates.UnitaryGaugeOnCharts
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace GlobalUnitaryGauge

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

def localUnitaryGauge (S : ConformalStructureData B) (c : Configuration 𝒜 2 2 RepresentationSpace) (O : Set X) (α : Fin 𝒜.numCharts → GaugePotential 2 2) (φ : 𝒜.LocalFamily RepresentationSpace)
    (a : Fin 𝒜.numCharts) (x : RealFourSpace) : RealFourSpace → GaugeAmbientAlgebra 2 2 :=
  haveI := Classical.propDecidable
  if h : ∃ g, IsUnitarySliceGaugeAt (S.metric.frame a) (𝒜.localize S.conformalFactor a) (c.potential a) (c.matterField a) (𝒜.chartTargetOver O a) (α a) (φ a) x g then h.choose
  else fun _ => 1

def gaugeTransformedMatterField (S : ConformalStructureData B) (c : Configuration 𝒜 2 2 RepresentationSpace) (O : Set X) (α : Fin 𝒜.numCharts → GaugePotential 2 2) (φ : 𝒜.LocalFamily RepresentationSpace) :
    𝒜.LocalFamily RepresentationSpace := fun a x => bifundamentalDoubletFirstRep.groupAction (star (localUnitaryGauge S c O α φ a x x)) (φ a x)

def gaugeTransformedPotential (S : ConformalStructureData B) (c : Configuration 𝒜 2 2 RepresentationSpace) (O : Set X) (α : Fin 𝒜.numCharts → GaugePotential 2 2) (φ : 𝒜.LocalFamily RepresentationSpace) :
    Fin 𝒜.numCharts → GaugePotential 2 2 := fun a x => pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (star (localUnitaryGauge S c O α φ a x x))) (α a x)

variable {e : Frame} {f : RealFourSpace → ℝ} {A : GaugePotential 2 2} {Φ : RealFourSpace → RepresentationSpace} {U : Set RealFourSpace} {α₀ : GaugePotential 2 2}
  {φ₀ : RealFourSpace → RepresentationSpace}

theorem isUnitarySliceGaugeAt_of_ball {x : RealFourSpace} {r : ℝ} {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (hsub : ball x r ⊆ U) (hU : IsSmoothUnitaryOn g (ball x r))
    (heq : ∀ z ∈ ball x r, gaugeTransform e g A z = seedPotential e f z + α₀ z ∧ bifundamentalDoubletFirstRep.groupAction (g z) (Φ z) = firstRepBasePointAtOne + φ₀ z) :
    ∀ z ∈ ball x r, IsUnitarySliceGaugeAt e f A Φ U α₀ φ₀ z g := by
  intro z hz
  refine ⟨r - dist z x, sub_pos.2 hz, ?_⟩
  have hs : ball z (r - dist z x) ⊆ ball x r := ball_subset_ball' (by linarith)
  exact ⟨hs.trans hsub, ⟨hU.contDiffOn.mono hs, fun w hw => hU.mem_unitary w (hs hw)⟩, fun w hw => heq w (hs hw)⟩

variable (S : ConformalStructureData B) (c : Configuration 𝒜 2 2 RepresentationSpace) (O : Set X) {α : Fin 𝒜.numCharts → GaugePotential 2 2} {φ : 𝒜.LocalFamily RepresentationSpace}

theorem isUnitarySliceGaugeAt_localUnitaryGauge {δ₀ : ℝ} (h : IsUnitaryGaugeOnCharts S c O δ₀ α φ) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTargetOver O a) :
    IsUnitarySliceGaugeAt (S.metric.frame a) (𝒜.localize S.conformalFactor a) (c.potential a) (c.matterField a) (𝒜.chartTargetOver O a) (α a) (φ a) x (localUnitaryGauge S c O α φ a x) := by
  have hex : ∃ g, IsUnitarySliceGaugeAt (S.metric.frame a) (𝒜.localize S.conformalFactor a) (c.potential a) (c.matterField a) (𝒜.chartTargetOver O a) (α a) (φ a) x g :=
    isLocallyGaugeEquivalent_iff.1 (h a).2.2 x hx
  unfold localUnitaryGauge
  rw [dif_pos hex]
  exact hex.choose_spec

theorem gaugeTransformed_eq_of_isUnitarySliceGaugeAt (hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary) {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (hT : OrbitTubularNeighborhood δ₀ n) (h : IsUnitaryGaugeOnCharts S c O δ₀ α φ)
    {a : Fin 𝒜.numCharts} {x : RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra 2 2}
    (hg : IsUnitarySliceGaugeAt (S.metric.frame a) (𝒜.localize S.conformalFactor a) (c.potential a) (c.matterField a) (𝒜.chartTargetOver O a) (α a) (φ a) x g) :
    gaugeTransformedMatterField S c O α φ a x = bifundamentalDoubletFirstRep.groupAction (star (g x)) (φ a x) ∧
      gaugeTransformedPotential S c O α φ a x = pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (star (g x))) (α a x) := by
  obtain ⟨hx, hu, he, -⟩ := hg.mem
  obtain ⟨-, hu', he', -⟩ := (isUnitarySliceGaugeAt_localUnitaryGauge S c O h hx).mem
  obtain ⟨h1, h2⟩ := groupAction_star_eq_of_mem_slice hV hT hu' hu he' he ((h a).1.mem_normalSlice x hx) ((h a).2.1 x hx)
  exact ⟨by simp only [gaugeTransformedMatterField, h1], by simp only [gaugeTransformedPotential, h2]⟩

end

end GlobalUnitaryGauge
end MonopoleEquations
