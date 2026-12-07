import MonopoleEquations.APrioriEstimates.GlobalUnitaryGaugeRestriction
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace GlobalUnitaryGauge

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem transitionPotential_seedPotential (hLP : InterpolatedPotentialIsConnection) (hV : BifundamentalDoubletFirstRepIsQuaternionicUnitary) (S : ConformalStructureData B) {Ω : Set X} (hok : S.Admissible Ω)
    {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) (hxΩ : (𝒜.chart a).symm x ∈ Ω) :
    transitionPotential (S.metric.frame a) (𝒜.transition a b) (B.liftedTransition a b) (seedPotential (S.metric.frame b) (𝒜.localize S.conformalFactor b)) x =
      seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) x := by
  obtain ⟨ζ, hζ, h1, hs⟩ := exists_smooth_bump_eq_one hok.isOpen hxΩ
  have hP := hLP S.metric hV hok.hasDiagonalTransitions hok.isOpen hok.normalizesImagIOn hζ hs hok.contMDiff_conformalFactor
  have hc := hP.eq_transitionPotential a b x hx
  have ha : 𝒜.localize ζ a x = 1 := h1
  have hb : 𝒜.localize ζ b (𝒜.transition a b x) = 1 := by rw [localize_transition ζ hx]; exact h1
  have key : seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) x = (S.metric.frame a).selfDualConnectionPotential x +
      𝒜.localize ζ a x • (S.metric.frame a).reducedPotentialDifference ((S.metric.frame a).scaledComplexGradient (1 / 4) (𝒜.localize S.conformalFactor a)) x := by
    rw [ha, one_smul, seedPotential_eq_add]
  rw [key, hc]
  apply transitionPotential_apply_congr
  rw [hb, one_smul, seedPotential_eq_add]
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

abbrev restrictedLocalData (S : ConformalStructureData B) (c : Configuration 𝒜 2 2 RepresentationSpace) (U : Set RealFourSpace) (a : Fin 𝒜.numCharts) : LocalConfiguration 2 2 RepresentationSpace :=
  (S.metric.localConfiguration c a).restrict U

theorem localData_wellFormed (S : ConformalStructureData B) {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : S.metric.IsSmoothConfiguration c) {U : Set RealFourSpace} (hU : IsOpen U)
    {a : Fin 𝒜.numCharts} (hsub : U ⊆ 𝒜.chartTarget a) : (restrictedLocalData S c U a).IsSmooth :=
  ⟨frame_smoothOn_mono (S.metric.frame_isSmoothOn a) hU hsub, (hc.isConnection.smooth a).mono hsub, (hc.isSmoothSection.1 a).mono hsub⟩

def IsUnitarySliceGaugeAt (e : Frame) (f : RealFourSpace → ℝ) (A : GaugePotential 2 2) (Φ : RealFourSpace → RepresentationSpace) (U : Set RealFourSpace) (α : GaugePotential 2 2)
    (φ : RealFourSpace → RepresentationSpace) (x : RealFourSpace) (g : RealFourSpace → GaugeAmbientAlgebra 2 2) : Prop :=
  ∃ r > 0, ball x r ⊆ U ∧ IsSmoothUnitaryOn g (ball x r) ∧ ∀ z ∈ ball x r,
    gaugeTransform e g A z = seedPotential e f z + α z ∧ bifundamentalDoubletFirstRep.groupAction (g z) (Φ z) = firstRepBasePointAtOne + φ z

variable {e : Frame} {f : RealFourSpace → ℝ} {A : GaugePotential 2 2} {Φ : RealFourSpace → RepresentationSpace} {U : Set RealFourSpace} {α : GaugePotential 2 2}
  {φ : RealFourSpace → RepresentationSpace}

theorem isLocallyGaugeEquivalent_iff {D : LocalConfiguration 2 2 RepresentationSpace} : D.IsLocallyGaugeEquivalent (fun y => seedPotential D.frame f y + α y) (fun y => firstRepBasePointAtOne + φ y) ↔
    ∀ y ∈ D.domain, ∃ g, IsUnitarySliceGaugeAt D.frame f D.potential D.spinor D.domain α φ y g := by
  constructor
  · intro h y hy
    obtain ⟨r, hr, g, h1, h2, h3⟩ := h y hy
    exact ⟨g, r, hr, h1, h2, h3⟩
  · intro h y hy
    obtain ⟨g, r, hr, h1, h2, h3⟩ := h y hy
    exact ⟨r, hr, g, h1, h2, h3⟩

theorem IsUnitarySliceGaugeAt.mem {x : RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (h : IsUnitarySliceGaugeAt e f A Φ U α φ x g) :
    x ∈ U ∧ g x ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ bifundamentalDoubletFirstRep.groupAction (g x) (Φ x) = firstRepBasePointAtOne + φ x ∧
      gaugeTransform e g A x = seedPotential e f x + α x := by
  obtain ⟨r, hr, h1, h2, h3⟩ := h
  have hx : x ∈ ball x r := mem_ball_self hr
  exact ⟨h1 hx, h2.mem_unitary x hx, (h3 x hx).2, (h3 x hx).1⟩

theorem IsUnitarySliceGaugeAt.mono {x : RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (h : IsUnitarySliceGaugeAt e f A Φ U α φ x g) {U' : Set RealFourSpace} (hU : U ⊆ U') :
    IsUnitarySliceGaugeAt e f A Φ U' α φ x g := by
  obtain ⟨r, hr, h1, h2, h3⟩ := h
  exact ⟨r, hr, h1.trans hU, h2, h3⟩

theorem IsUnitarySliceGaugeAt.congr_of_eqOn {x : RealFourSpace} {g : RealFourSpace → GaugeAmbientAlgebra 2 2} (h : IsUnitarySliceGaugeAt e f A Φ U α φ x g) {α' : GaugePotential 2 2}
    {φ' : RealFourSpace → RepresentationSpace} (hα : ∀ z ∈ U, α z = α' z) (hφ : ∀ z ∈ U, φ z = φ' z) :
    IsUnitarySliceGaugeAt e f A Φ U α' φ' x g := by
  obtain ⟨r, hr, h1, h2, h3⟩ := h
  refine ⟨r, hr, h1, h2, fun z hz => ?_⟩
  rw [← hα z (h1 hz), ← hφ z (h1 hz)]
  exact h3 z hz

end

end GlobalUnitaryGauge
end MonopoleEquations
