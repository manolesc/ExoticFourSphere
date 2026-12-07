import MonopoleEquations.ThinTubeGluing.IneffectiveKernelGroup
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
import MonopoleEquations.BubblingCompactness.ConvergenceHypothesesLocalAnalysis
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace RealizationUniqueness
open PlanarFieldEquations DeckPeriodicTubeSolutions

def IsCentralUnitary (z : GaugeAmbientAlgebra 2 2) : Prop := z ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ ∀ g, z * g = g * z

theorem mem_unitary_components_of_mem_unitary {k : SpinGaugeMonoid 2 2} (h : k ∈ unitary (SpinGaugeMonoid 2 2)) :
    k.1 ∈ unitary ℍ ∧ k.2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [Unitary.mem_iff] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨Unitary.mem_iff.2 ⟨?_, ?_⟩, Unitary.mem_iff.2 ⟨?_, ?_⟩⟩
  · simpa using congrArg Prod.fst h1
  · simpa using congrArg Prod.fst h2
  · simpa using congrArg (fun t : SpinGaugeMonoid 2 2 => t.2.2) h1
  · simpa using congrArg (fun t : SpinGaugeMonoid 2 2 => t.2.2) h2

theorem groupAction_mul_apply (g h : GaugeAmbientAlgebra 2 2) (v : RepresentationSpace) : bifundamentalDoubletFirstRep.groupAction (g * h) v = bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.groupAction h v) := by
  rw [(QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary).groupAction_mul]; rfl

theorem groupAction_one_apply (v : RepresentationSpace) : bifundamentalDoubletFirstRep.groupAction 1 v = v := by
  rw [(QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary).groupAction_one]; rfl

theorem groupAction_quaternionMul_comm (g : GaugeAmbientAlgebra 2 2) (a : ℍ) (v : RepresentationSpace) :
    bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.quaternionMul a v) = bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.groupAction g v) := by
  have := congrArg (fun f : RepresentationSpace →L[ℝ] RepresentationSpace => f v) ((QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary).groupAction_commute_quaternionMul g a)
  simpa using this

theorem groupAction_star_apply_of_eq {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) {v w : RepresentationSpace} (h : bifundamentalDoubletFirstRep.groupAction g v = w) :
    bifundamentalDoubletFirstRep.groupAction (star g) w = v := by
  rw [← h, ← groupAction_mul_apply, unitary_star_mul_self hg, groupAction_one_apply]

theorem quaternionMul_injective_of_mem_unitary {p : ℍ} (hp : p ∈ unitary ℍ) {v w : RepresentationSpace} (h : bifundamentalDoubletFirstRep.quaternionMul p v = bifundamentalDoubletFirstRep.quaternionMul p w) : v = w := by
  have key : ∀ u : RepresentationSpace, bifundamentalDoubletFirstRep.quaternionMul (star p) (bifundamentalDoubletFirstRep.quaternionMul p u) = u := by
    intro u
    have := congrArg (fun f : RepresentationSpace →L[ℝ] RepresentationSpace => f u) ((QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary).quaternionMul_mul (star p) p)
    simp only [Unitary.star_mul_self_of_mem hp, (QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary).quaternionMul_one] at this
    exact this.symm
  rw [← key v, h, key w]

theorem positiveAction_apply (k : SpinGaugeMonoid 2 2) (v : RepresentationSpace) : bifundamentalDoubletFirstRep.positiveAction k v = bifundamentalDoubletFirstRep.quaternionMul k.1 (bifundamentalDoubletFirstRep.groupAction k.2.2 v) := rfl

def starCLM : GaugeAmbientAlgebra 2 2 →L[ℝ] GaugeAmbientAlgebra 2 2 := (starL' ℝ : GaugeAmbientAlgebra 2 2 ≃L[ℝ] GaugeAmbientAlgebra 2 2).toContinuousLinearMap

theorem contDiffOn_star {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → GaugeAmbientAlgebra 2 2} {s : Set E}
    (h : ContDiffOn ℝ ∞ f s) : ContDiffOn ℝ ∞ (fun y => star (f y)) s := by
  show ContDiffOn ℝ ∞ (starCLM ∘ f) s
  exact starCLM.contDiff.comp_contDiffOn h

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem chart_mem_overlap {a b : Fin 𝒜.numCharts} {p : X} (ha : p ∈ (𝒜.chart a).source) (hb : p ∈ (𝒜.chart b).source) :
    𝒜.chart a p ∈ 𝒜.overlap a b :=
  ⟨(𝒜.chart a).map_source ha, by rw [Set.mem_preimage, (𝒜.chart a).left_inv ha]; exact hb⟩

theorem transition_chart_apply {a b : Fin 𝒜.numCharts} {p : X} (ha : p ∈ (𝒜.chart a).source) : 𝒜.transition a b (𝒜.chart a p) = 𝒜.chart b p := by
  simp [FiniteAtlas.transition, (𝒜.chart a).left_inv ha]

theorem chart_mem_chartTargetOver {a : Fin 𝒜.numCharts} {p : X} {Y : Set X} (ha : p ∈ (𝒜.chart a).source) (hY : p ∈ Y) :
    𝒜.chart a p ∈ 𝒜.chartTargetOver Y a :=
  ⟨(𝒜.chart a).map_source ha, by rw [Set.mem_preimage, (𝒜.chart a).left_inv ha]; exact hY⟩

variable (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜)

def gaugeTransition (a b : Fin 𝒜.numCharts) (p : X) : GaugeAmbientAlgebra 2 2 := (B.liftedTransition a b (𝒜.chart a p)).2.2

def transportGauge (a b : Fin 𝒜.numCharts) (p : X) (G : GaugeAmbientAlgebra 2 2) : GaugeAmbientAlgebra 2 2 := gaugeTransition B a b p * G * star (gaugeTransition B a b p)

variable {B}

theorem gaugeTransition_mem_unitary {a b : Fin 𝒜.numCharts} {p : X} (ha : p ∈ (𝒜.chart a).source) (hb : p ∈ (𝒜.chart b).source) :
    gaugeTransition B a b p ∈ unitary (GaugeAmbientAlgebra 2 2) := (mem_unitary_components_of_mem_unitary (B.liftedTransition_mem_unitary a b _ (chart_mem_overlap ha hb))).2

theorem gaugeTransition_cocycle {a b c : Fin 𝒜.numCharts} {p : X} (ha : p ∈ (𝒜.chart a).source) (hb : p ∈ (𝒜.chart b).source)
    (hc : p ∈ (𝒜.chart c).source) : ∃ z, IsCentralUnitary z ∧ gaugeTransition B a b p * gaugeTransition B b c p = z * gaugeTransition B a c p := by
  obtain ⟨z, hz, hev⟩ := B.exists_isIneffectiveCentral_mul_eq a b c (𝒜.chart a p) ⟨chart_mem_overlap ha hb, chart_mem_overlap ha hc⟩
  have e1 := hev.self_of_nhds
  rw [transition_chart_apply ha] at e1
  refine ⟨z.2.2, ⟨(mem_unitary_components_of_mem_unitary hz.1).2, fun g => ?_⟩, ?_⟩
  · simpa using congrArg (fun t : SpinGaugeMonoid 2 2 => t.2.2) (hz.2.1 (1, 1, g))
  · simpa [gaugeTransition] using congrArg (fun t : SpinGaugeMonoid 2 2 => t.2.2) e1

theorem isCentralUnitary_gaugeTransition_self {a : Fin 𝒜.numCharts} {p : X} (ha : p ∈ (𝒜.chart a).source) : IsCentralUnitary (gaugeTransition B a a p) := by
  obtain ⟨z, hz, e⟩ := gaugeTransition_cocycle (B := B) ha ha ha
  have hu := gaugeTransition_mem_unitary (B := B) ha ha
  have : gaugeTransition B a a p = z := by
    calc gaugeTransition B a a p = gaugeTransition B a a p * gaugeTransition B a a p * star (gaugeTransition B a a p) := by
          rw [mul_assoc, unitary_mul_star_self hu, mul_one]
      _ = z := by rw [e, mul_assoc, unitary_mul_star_self hu, mul_one]
  rw [this]; exact hz

theorem transportGauge_self {a : Fin 𝒜.numCharts} {p : X} (ha : p ∈ (𝒜.chart a).source) (G : GaugeAmbientAlgebra 2 2) : transportGauge B a a p G = G := by
  have h := isCentralUnitary_gaugeTransition_self (B := B) ha
  rw [transportGauge, h.2, mul_assoc, unitary_mul_star_self h.1, mul_one]

theorem transportGauge_transportGauge {a b c : Fin 𝒜.numCharts} {p : X} (ha : p ∈ (𝒜.chart a).source) (hb : p ∈ (𝒜.chart b).source)
    (hc : p ∈ (𝒜.chart c).source) (G : GaugeAmbientAlgebra 2 2) : transportGauge B a b p (transportGauge B b c p G) = transportGauge B a c p G := by
  obtain ⟨z, hz, e⟩ := gaugeTransition_cocycle (B := B) ha hb hc
  have : transportGauge B a b p (transportGauge B b c p G)
      = (gaugeTransition B a b p * gaugeTransition B b c p) * G * star (gaugeTransition B a b p * gaugeTransition B b c p) := by
    simp only [transportGauge, star_mul, mul_assoc]
  rw [this, e, star_mul, transportGauge]
  set K := gaugeTransition B a c p
  calc z * K * G * (star K * star z) = K * (z * G) * (star K * star z) := by
        rw [hz.2 K]; simp only [mul_assoc]
    _ = K * (G * z) * (star K * star z) := by rw [hz.2 G]
    _ = K * G * (z * star K) * star z := by simp only [mul_assoc]
    _ = K * G * (star K * z) * star z := by rw [hz.2 (star K)]
    _ = K * G * star K * (z * star z) := by simp only [mul_assoc]
    _ = K * G * star K := by rw [unitary_mul_star_self hz.1, mul_one]

theorem transportGauge_central_mul {a b : Fin 𝒜.numCharts} {p : X} {γ : GaugeAmbientAlgebra 2 2}
    (hγ : ∀ g, γ * g = g * γ) (G : GaugeAmbientAlgebra 2 2) : transportGauge B a b p (γ * G) = γ * transportGauge B a b p G := by
  simp only [transportGauge, ← mul_assoc]; rw [hγ]

theorem transportGauge_mem_unitary {a b : Fin 𝒜.numCharts} {p : X} (ha : p ∈ (𝒜.chart a).source) (hb : p ∈ (𝒜.chart b).source)
    {G : GaugeAmbientAlgebra 2 2} (hG : G ∈ unitary (GaugeAmbientAlgebra 2 2)) : transportGauge B a b p G ∈ unitary (GaugeAmbientAlgebra 2 2) :=
  unitary_mul_mem (unitary_mul_mem (gaugeTransition_mem_unitary ha hb) hG) (star_mem_unitary (gaugeTransition_mem_unitary ha hb))

def CarriesMatterField (c₀ c₀' : Configuration 𝒜 2 2 RepresentationSpace) (a : Fin 𝒜.numCharts) (p : X) (G : GaugeAmbientAlgebra 2 2) : Prop :=
  bifundamentalDoubletFirstRep.groupAction G (c₀.matterField a (𝒜.chart a p)) = c₀'.matterField a (𝒜.chart a p)

theorem carriesMatterField_transportGauge (M : CompatibleMetric B) {Y : Set X} {c₀ c₀' : Configuration 𝒜 2 2 RepresentationSpace} (hc : M.IsSmoothConfigurationOn Y c₀)
    (hc' : M.IsSmoothConfigurationOn Y c₀') {a b : Fin 𝒜.numCharts} {p : X} (hpY : p ∈ Y) (ha : p ∈ (𝒜.chart a).source)
    (hb : p ∈ (𝒜.chart b).source) {G : GaugeAmbientAlgebra 2 2} (hG : CarriesMatterField c₀ c₀' b p G) :
    CarriesMatterField c₀ c₀' a p (transportGauge B a b p G) := by
  have hx : 𝒜.chart a p ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Y a := ⟨chart_mem_overlap ha hb, chart_mem_chartTargetOver ha hpY⟩
  have e := (hc.eq_transition_on_overlap a b _ hx).2
  have e' := (hc'.eq_transition_on_overlap a b _ hx).2
  rw [transition_chart_apply ha] at e e'
  have hK := gaugeTransition_mem_unitary (B := B) ha hb
  unfold CarriesMatterField at hG ⊢
  rw [e, e', positiveAction_apply, positiveAction_apply, groupAction_quaternionMul_comm]
  congr 1
  simp only [transportGauge, gaugeTransition] at hK ⊢
  rw [← groupAction_mul_apply, mul_assoc, mul_assoc, unitary_star_mul_self hK, mul_one, groupAction_mul_apply, hG]

end
end RealizationUniqueness
end MonopoleEquations
