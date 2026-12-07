import MonopoleEquations.BubbleTreeModels.BubbleTreeIsomorphism
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.RegularPointChartCover
open MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem smoothConvergenceOn_mono {ι E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {l : Filter ι} {U U' : Set E} {f : ι → E → W} {g : E → W} (h : TendstoSmoothLocally l U f g)
    (hU' : IsOpen U') (hs : U' ⊆ U) : TendstoSmoothLocally l U' f g :=
  ⟨hU', h.contDiffOn.mono hs, fun x hx k => h.tendsto_iteratedFDeriv x (hs hx) k⟩

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

theorem isOpen_overlap (a b : Fin 𝒜.numCharts) : IsOpen (𝒜.overlap a b) :=
  (𝒜.chart a).isOpen_inter_preimage_symm (𝒜.chart b).open_source

theorem chartTargetOff_compl_empty_eq (a : Fin 𝒜.numCharts) : 𝒜.chartTargetOver (↑(∅ : Finset X))ᶜ a = 𝒜.chartTarget a := by simp [FiniteAtlas.chartTargetOver]

theorem gaugeTransformPotential_one (e : Frame) (A : GaugePotential r s) : gaugeTransform e (fun _ => (1 : GaugeAmbientAlgebra r s)) A = A := by
  funext x; ext i : 1; simp [gaugeTransform, InfinitesimalGaugeAlgebra.adjointAction_one, Frame.directionalDeriv]

theorem contDiffOn_liftedTransition {B : LiftedPrincipalBundle P 𝒜} (B' : B.EquivalentOffFinite) (a b : Fin 𝒜.numCharts) : ContDiffOn ℝ ∞ (SpinGaugeMonoid.gaugePart (B'.1.liftedTransition a b)) (𝒜.overlap a b) :=
  (contDiff_snd.comp contDiff_snd).comp_contDiffOn (B'.1.contDiffOn_liftedTransition a b)

variable [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜}

def RegularPointOfFinrank (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) (b ε : ℝ) (d : ℕ) : Type :=
  {q : B.EquivalentOffFinite × StabilizedConfiguration 𝒜 r s V p.numWords // MemThickenedRegion 𝒟 p b ε q.1 q.2 ∧ q.2.time ∈ Icc (0 : ℝ) 1 ∧
    p.finrankSpan (q.1.metric 𝒟.metric q.2.time) q.2.configuration = d}

theorem contDiffOn_potential_of_memThickenedRegion {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {b ε : ℝ} {B' : B.EquivalentOffFinite} {z : StabilizedConfiguration 𝒜 r s V p.numWords}
    (h : MemThickenedRegion 𝒟 p b ε B' z) (a : Fin 𝒜.numCharts) : ContDiffOn ℝ ∞ (z.configuration.potential a) (𝒜.chartTarget a) := h.isSolution.isSmoothConfiguration.isConnection.smooth a

theorem contDiffOn_matterField_of_memThickenedRegion {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {b ε : ℝ} {B' : B.EquivalentOffFinite} {z : StabilizedConfiguration 𝒜 r s V p.numWords}
    (h : MemThickenedRegion 𝒟 p b ε B' z) (a : Fin 𝒜.numCharts) : ContDiffOn ℝ ∞ (z.configuration.matterField a) (𝒜.chartTarget a) := h.isSolution.isSmoothConfiguration.isSmoothSection.1 a

def smoothConvergenceTopology (hST : SmoothConvergenceSecondCountable) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (U : Set RealFourSpace) (hU : IsOpen U) : TopologicalSpace {f : RealFourSpace → W // ContDiffOn ℝ ∞ f U} :=
  (hST W U hU).choose

section
variable [FiniteDimensional ℝ V] (hST : SmoothConvergenceSecondCountable) (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) (b ε : ℝ) (d : ℕ)

def potentialOnChart (a : Fin 𝒜.numCharts) (x : RegularPointOfFinrank 𝒟 p b ε d) : {f : RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s) // ContDiffOn ℝ ∞ f (𝒜.chartTarget a)} :=
  ⟨x.1.2.configuration.potential a, contDiffOn_potential_of_memThickenedRegion x.2.1 a⟩

def matterFieldOnChart (a : Fin 𝒜.numCharts) (x : RegularPointOfFinrank 𝒟 p b ε d) : {f : RealFourSpace → V // ContDiffOn ℝ ∞ f (𝒜.chartTarget a)} :=
  ⟨x.1.2.configuration.matterField a, contDiffOn_matterField_of_memThickenedRegion x.2.1 a⟩

def gaugeTransitionOnOverlap (a c : Fin 𝒜.numCharts) (x : RegularPointOfFinrank 𝒟 p b ε d) : {f : RealFourSpace → GaugeAmbientAlgebra r s // ContDiffOn ℝ ∞ f (𝒜.overlap a c)} :=
  ⟨SpinGaugeMonoid.gaugePart (x.1.1.1.liftedTransition a c), contDiffOn_liftedTransition x.1.1 a c⟩

def timeAndParameters (x : RegularPointOfFinrank 𝒟 p b ε d) : ℝ × StandardInnerSpace p.numWords × StandardInnerSpace p.numWords := (x.1.2.time, x.1.2.spinorParameter, x.1.2.curvatureParameter)

def inducedTopologyFamily : Unit ⊕ Fin 𝒜.numCharts ⊕ Fin 𝒜.numCharts ⊕ (Fin 𝒜.numCharts × Fin 𝒜.numCharts) → TopologicalSpace (RegularPointOfFinrank 𝒟 p b ε d)
  | .inl _ => TopologicalSpace.induced (timeAndParameters 𝒟 p b ε d) inferInstance
  | .inr (.inl a) => TopologicalSpace.induced (potentialOnChart 𝒟 p b ε d a) (smoothConvergenceTopology hST _ _ (isOpen_chartTarget a))
  | .inr (.inr (.inl a)) => TopologicalSpace.induced (matterFieldOnChart 𝒟 p b ε d a) (smoothConvergenceTopology hST _ _ (isOpen_chartTarget a))
  | .inr (.inr (.inr (a, c))) => TopologicalSpace.induced (gaugeTransitionOnOverlap 𝒟 p b ε d a c) (smoothConvergenceTopology hST _ _ (isOpen_overlap a c))

def infInducedTopology : TopologicalSpace (RegularPointOfFinrank 𝒟 p b ε d) := ⨅ i, inducedTopologyFamily hST 𝒟 p b ε d i

theorem secondCountableTopology_infInducedTopology : @SecondCountableTopology _ (infInducedTopology hST 𝒟 p b ε d) := by
  refine TopologicalSpace.secondCountableTopology_iInf fun i => ?_
  rcases i with _ | a | a | ⟨a, c⟩
  · exact TopologicalSpace.secondCountableTopology_induced _ _ _
  · exact @TopologicalSpace.secondCountableTopology_induced _ _ (smoothConvergenceTopology hST _ _ (isOpen_chartTarget a)) (hST _ _ (isOpen_chartTarget a)).choose_spec.1 _
  · exact @TopologicalSpace.secondCountableTopology_induced _ _ (smoothConvergenceTopology hST _ _ (isOpen_chartTarget a)) (hST _ _ (isOpen_chartTarget a)).choose_spec.1 _
  · exact @TopologicalSpace.secondCountableTopology_induced _ _ (smoothConvergenceTopology hST _ _ (isOpen_overlap a c)) (hST _ _ (isOpen_overlap a c)).choose_spec.1 _

end

end MonopoleEquations.RegularPointChartCover
