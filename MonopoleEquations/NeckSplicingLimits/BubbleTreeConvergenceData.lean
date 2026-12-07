import MonopoleEquations.NeckSplicingLimits.BlowUpSequencesEnergyAtoms
import MonopoleEquations.LinearizationLimits.GaugeActionConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

section
variable {ι : Type} {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ}
abbrev frameSeq (𝒟 : DeformationPath B) (z : ι → StabilizedConfiguration 𝒜 r s V N) (a : Fin 𝒜.numCharts) : ι → Frame := fun n => (𝒟.metric (z n).time).frame a
abbrev potentialSeq (z : ι → StabilizedConfiguration 𝒜 r s V N) (a : Fin 𝒜.numCharts) : ι → GaugePotential r s := fun n => (z n).configuration.potential a
abbrev coordinatePotentialSeq (𝒟 : DeformationPath B) (z : ι → StabilizedConfiguration 𝒜 r s V N) (a : Fin 𝒜.numCharts) : ι → GaugePotential r s :=
  fun n => coordinatePotential ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a)
abbrev BubbleTree.chartBasePoint (T : BubbleTree B N k) (v : Fin T.numVertices) : RealFourSpace := 𝒜.chart (T.chartIndex v) (T.basePoint v)
abbrev BubbleTree.rescalingLinearSeq (T : BubbleTree B N k) (𝒟 : DeformationPath B) (z : ι → StabilizedConfiguration 𝒜 r s V N) (zv : Fin T.numVertices → ι → RealFourSpace) (v : Fin T.numVertices) :
    ι → RealFourSpace →L[ℝ] RealFourSpace := fun n => frameLeftRightMulConj ((𝒟.metric (z n).time).frame (T.chartIndex v)) (zv v n) (T.spinFrame v)
abbrev BubbleTree.limitRescalingLinear (T : BubbleTree B N k) (𝒟 : DeformationPath B) (v : Fin T.numVertices) : RealFourSpace →L[ℝ] RealFourSpace :=
  frameLeftRightMulConj ((𝒟.metric T.configuration.time).frame (T.chartIndex v)) (T.chartBasePoint v) (T.spinFrame v)
def rescaledCoordinateChange (e e₂ : Frame) (z z₂ : RealFourSpace) (lam : ℝ) (pq pq₂ : ℍ × ℍ) (χ : RealFourSpace → RealFourSpace) (y : RealFourSpace) : RealFourSpace :=
  (frameLeftRightMulConj e z pq).inverse (lam⁻¹ • (χ (rescalingMap e₂ z₂ lam pq₂ y) - z))
def rescaledGaugeChange (e e₂ : Frame) (z z₂ : RealFourSpace) (lam : ℝ) (pq pq₂ : ℍ × ℍ) (χ : RealFourSpace → RealFourSpace) (κ g : RealFourSpace → GaugeAmbientAlgebra r s) (y : RealFourSpace) :
    GaugeAmbientAlgebra r s := g (rescaledCoordinateChange e e₂ z z₂ lam pq pq₂ χ y) * κ (χ (rescalingMap e₂ z₂ lam pq₂ y))
end

structure BubbleTreeConvergence [MeasurableSpace X] {ι : Type} (l : Filter ι) {B : LiftedPrincipalBundle P 𝒜} (hB : GaugeEquivalentOffFinite B B)
    (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) {k : ℕ} (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords)
    (T : BubbleTree B p.numWords k) (S : Finset X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ)
    (zv : Fin T.numVertices → ι → RealFourSpace) (lam : Fin T.numVertices → ι → ℝ) (gv : Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s) : Prop where
  tendstoModGaugeOffFinite : TendstoModGaugeOffFinite l 𝒟.metric (fun _ => ⟨B, hB⟩) (fun n => (z n).time) (fun n => (z n).configuration) T.bundle T.configuration.time T.configuration.configuration S g
  energyConcentration : EnergyConcentration l 𝒟.metric (fun n => (z n).time) (fun n => (z n).configuration) T.configuration.time T.configuration.configuration S m
  mem_iff_exists_basePoint : ∀ x, x ∈ S ↔ ∃ v, T.basePoint v = x
  eventually_time_mem_and_isSmoothConfiguration : ∀ᶠ n in l, (z n).time ∈ Icc (-1 : ℝ) 2 ∧ (𝒟.metric (z n).time).IsSmoothConfiguration (z n).configuration
  parent_lt_and_basePoint_eq : ∀ v u, T.parent v = some u → u < v ∧ T.basePoint v = T.basePoint u ∧ T.chartIndex v = T.chartIndex u
  basePoint_mem_source : ∀ v, T.basePoint v ∈ (𝒜.chart (T.chartIndex v)).source ∧ (T.parent v = none → T.attachingPoint v = 𝒜.chart (T.chartIndex v) (T.basePoint v))
  siblings_distinct : ∀ v w, v ≠ w → T.parent v = T.parent w →
    (T.parent v = none → T.basePoint v ≠ T.basePoint w) ∧ (T.parent v ≠ none → T.attachingPoint v ≠ T.attachingPoint w)
  bubble_isSmoothAntiSelfDual : ∀ v, (T.bubble v).IsSmoothAntiSelfDual
  isBlowUpSequenceAt : ∀ v, IsBlowUpSequenceAt l (zv v) (lam v) (T.spinFrame v) (T.chartBasePoint v)
  scale_ratio_tendsto_zero : ∀ v u, T.parent v = some u → Tendsto (fun n => lam v n / lam u n) l (𝓝 0) ∧
    ∃ y : ι → RealFourSpace, Tendsto y l (𝓝 (T.attachingPoint v)) ∧
      ∀ᶠ n in l, zv v n = rescalingMap ((𝒟.metric (z n).time).frame (T.chartIndex v)) (zv u n) (lam u n) (T.spinFrame u) (y n)
  tendstoRescaledPotentialAwayFrom : ∀ v, TendstoRescaledPotentialAwayFrom l (frameSeq 𝒟 z (T.chartIndex v)) (potentialSeq z (T.chartIndex v)) (zv v) (lam v) (T.spinFrame v) (gv v) (T.childAttachPoints v) (T.bubble v).potential
  neckPointwiseDecay_fieldStrength : ∀ v, NeckPointwiseDecay l (fun n x => ‖fieldStrength (frameSeq 𝒟 z (T.chartIndex v) n) (potentialSeq z (T.chartIndex v) n) x‖) (zv v) (lam v)
    (parentScale T.parent lam v)
structure BubbleTreeNeckGauges [MeasurableSpace X] {ι : Type} (l : Filter ι) {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) {N k : ℕ}
    (z : ι → StabilizedConfiguration 𝒜 r s V N) (T : BubbleTree B N k) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (zv : Fin T.numVertices → ι → RealFourSpace)
    (lam : Fin T.numVertices → ι → ℝ) (gv : Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s) : Prop where
  gaugeIdentification_mem_unitary : ∀ v, T.gaugeIdentification v ∈ unitary (GaugeAmbientAlgebra r s)
  hasNeckAlmostFlatGauge_of_parent : ∀ v u, T.parent v = some u → HasNeckAlmostFlatGauge l (coordinatePotentialSeq 𝒟 z (T.chartIndex v)) (zv v) (lam v) (T.rescalingLinearSeq 𝒟 z zv v) (gv v) (T.bubble v).clutchingMap
    (zv u) (lam u) (T.rescalingLinearSeq 𝒟 z zv u) (gv u) (T.gaugeIdentification v)
  neckData_of_parent_eq_none : ∀ v, T.parent v = none → HasNeckAlmostFlatGauge l (coordinatePotentialSeq 𝒟 z (T.chartIndex v)) (zv v) (lam v) (T.rescalingLinearSeq 𝒟 z zv v) (gv v) (T.bubble v).clutchingMap
    (fun _ => 0) (fun _ => 1) (fun _ => ContinuousLinearMap.id ℝ RealFourSpace) (fun n => g n (T.chartIndex v)) (T.gaugeIdentification v)
def TendstoBubbleProfiles {ι : Type} (l : Filter ι) {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) {p : ThickeningChoice 𝒜 r s V} {k : ℕ}
    (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords) (T : BubbleTree B p.numWords k) (zv : Fin T.numVertices → ι → RealFourSpace) (lam : Fin T.numVertices → ι → ℝ) (gv : Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s)
    (u : ι → 𝒜.LocalFamily V) (ψ : Fin T.numVertices → RealFourSpace → V) : Prop :=
  ∀ v, TendstoSmoothLocally l (T.childAttachPoints v)ᶜ (fun n y => lam v n ^ 2 • P.groupAction (gv v n y)
    (P.quaternionMul (T.spinFrame v).2 (u n (T.chartIndex v) (rescalingMap ((𝒟.metric (z n).time).frame (T.chartIndex v)) (zv v n) (lam v n) (T.spinFrame v) y)))) (ψ v)
def BubbleTree.changeChartsCentre {ι : Type} {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ} (T : BubbleTree B N k) (ch' : Fin T.numVertices → Fin 𝒜.numCharts)
    (zv : Fin T.numVertices → ι → RealFourSpace) (v : Fin T.numVertices) (n : ι) : RealFourSpace := 𝒜.transition (T.chartIndex v) (ch' v) (zv v n)
def BubbleTree.changeChartsGauge {ι : Type} {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V} {k : ℕ} (T : BubbleTree B p.numWords k) (𝒟 : DeformationPath B)
    (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords) (ch' : Fin T.numVertices → Fin 𝒜.numCharts) (zv : Fin T.numVertices → ι → RealFourSpace) (lam : Fin T.numVertices → ι → ℝ)
    (gv : Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s) (v : Fin T.numVertices) (n : ι) : RealFourSpace → GaugeAmbientAlgebra r s :=
  rescaledGaugeChange (frameSeq 𝒟 z (T.chartIndex v) n) (frameSeq 𝒟 z (ch' v) n) (zv v n) (T.changeChartsCentre ch' zv v n) (lam v n) (T.spinFrame v)
    ((T.changeCharts ch').spinFrame v) (𝒜.transition (ch' v) (T.chartIndex v)) (SpinGaugeMonoid.gaugePart (B.liftedTransition (T.chartIndex v) (ch' v))) (gv v n)

def RescaledConvergenceChartInvariant : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (ι : Type) (l : Ultrafilter ι) (O O₂ : Set RealFourSpace)
  (ψ χ : RealFourSpace → RealFourSpace) (κ : RealFourSpace → SpinGaugeMonoid r s) (e e₂ : ι → Frame) (e' e₂' : Frame) (A A₂ : ι → GaugePotential r s) (z : ι → RealFourSpace)
  (lam : ι → ℝ) (pq : ℍ × ℍ) (x₀ : RealFourSpace), x₀ ∈ O → e'.IsSmoothOn O → e₂'.IsSmoothOn O₂ →
  TendstoSmoothLocally (l : Filter ι) O e e' → TendstoSmoothLocally (l : Filter ι) O₂ e₂ e₂' → ContDiffOn ℝ ∞ χ O₂ → MapsTo χ O₂ O →
  (∀ x ∈ O, χ (ψ x) = x) → (∀ x ∈ O₂, ψ (χ x) = x) →
  (∀ᶠ n in (l : Filter ι), IsTransition (e n) O (e₂ n) O₂ ψ κ ∧ ContDiffOn ℝ ∞ (A₂ n) O₂ ∧
    ∀ x ∈ O, A n x = transitionPotential (e n) ψ κ (A₂ n) x) → IsBlowUpSequenceAt (l : Filter ι) z lam pq x₀ →
  let z₂ : ι → RealFourSpace := fun n => ψ (z n)
  let pq₂ : ℍ × ℍ := (pq.1 * (κ x₀).1, pq.2 * (κ x₀).2.1)
  let τ : ι → RealFourSpace → RealFourSpace := fun n => rescaledCoordinateChange (e n) (e₂ n) (z n) (z₂ n) (lam n) pq pq₂ χ
  IsBlowUpSequenceAt (l : Filter ι) z₂ lam pq₂ (ψ x₀) ∧ TendstoSmoothLocally (l : Filter ι) univ τ id ∧
  (fderiv ℝ χ (ψ x₀)).IsInvertible ∧
  (∀ᶠ n in (l : Filter ι), (∀ y, rescalingMap (e n) (z n) (lam n) pq (τ n y) = χ (rescalingMap (e₂ n) (z₂ n) (lam n) pq₂ y)) ∧
    EqOn (coordinatePotential (e₂ n) (A₂ n)) (gaugeTransform Frame.flat (fun x => star (SpinGaugeMonoid.gaugePart κ (χ x)))
      (pullbackPotential (coordinatePotential (e n) (A n)) χ (fderiv ℝ χ))) O₂ ∧
    ∀ x ∈ O₂, ‖fieldStrength (e₂ n) (A₂ n) x‖ = ‖fieldStrength (e n) (A n) (χ x)‖) ∧
  (∀ (y : ι → RealFourSpace) y₀, Tendsto y l (𝓝 y₀) → ∃ y₂ : ι → RealFourSpace, Tendsto y₂ l (𝓝 y₀) ∧ ∀ᶠ n in (l : Filter ι),
    ψ (rescalingMap (e n) (z n) (lam n) pq (y n)) = rescalingMap (e₂ n) (z₂ n) (lam n) pq₂ (y₂ n)) ∧
  ∀ (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (K : Set RealFourSpace) (A' : GaugePotential r s), TendstoRescaledPotentialAwayFrom (l : Filter ι) e A z lam pq g K A' →
    let g₂ : ι → RealFourSpace → GaugeAmbientAlgebra r s := fun n => rescaledGaugeChange (e n) (e₂ n) (z n) (z₂ n) (lam n) pq pq₂ χ (SpinGaugeMonoid.gaugePart κ) (g n)
    TendstoRescaledPotentialAwayFrom (l : Filter ι) e₂ A₂ z₂ lam pq₂ g₂ K A' ∧ ∀ (u u₂ : ι → RealFourSpace → V) (u' : RealFourSpace → V),
      (∀ᶠ n in (l : Filter ι), ∀ x ∈ O, u n x = P.negativeAction (κ x) (u₂ n (ψ x))) →
      TendstoSmoothLocally (l : Filter ι) Kᶜ (fun n y => lam n ^ 2 • P.groupAction (g n y)
        (P.quaternionMul pq.2 (u n (rescalingMap (e n) (z n) (lam n) pq y)))) u' →
      TendstoSmoothLocally (l : Filter ι) Kᶜ (fun n y => lam n ^ 2 • P.groupAction (g₂ n y)
        (P.quaternionMul pq₂.2 (u₂ n (rescalingMap (e₂ n) (z₂ n) (lam n) pq₂ y)))) u'

def RootLimitAtomConvergence : Prop := ForallTendstoModGauge fun r s _ _ _ _ X _ _ _ _ 𝒜 _ M _ l _ tn cn _ t' c' S _ =>
  ∀ m : X → GaugeFactor r s → ℕ, EnergyConcentration l M tn cn t' c' S m → ∀ q ∈ S, ∀ a, q ∈ (𝒜.chart a).source →
  TendstoSmoothLocally (l : Filter _) (𝒜.chartTarget a) (fun n => (M (tn n)).frame a) ((M t').frame a) ∧
  IsConcentratingEnergyAtomAt (l : Filter _) (fun n => (M (tn n)).frame a) (fun n => (cn n).potential a) (𝒜.chart a q)
    ⟨fun _ => 𝒜.chart a q, fun _ => 1, ∑ f, m q f⟩

def BubbleTreeCombinatorics : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V (ThickeningChoice.numWords p)) (T : BubbleTree B (ThickeningChoice.numWords p) k) (S : Finset X) (g : ι → FiniteAtlas.LocalFamily 𝒜 (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (zv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace) (lam : Fin (BubbleTree.numVertices T) → ι → ℝ) (gv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace → GaugeAmbientAlgebra r s), BubbleTreeConvergence (l : Filter ι) hB 𝒟 p z T S g m zv lam gv →
  (AffineChartForest (l : Filter ι) T.parent T.attachingPoint T.chartBasePoint zv lam (T.rescalingLinearSeq 𝒟 z zv) (T.limitRescalingLinear 𝒟) ∧
  (∀ a, TendstoSmoothLocally (l : Filter ι) (𝒜.chartTarget a) (frameSeq 𝒟 z a) ((𝒟.metric T.configuration.time).frame a)) ∧
  (∀ v, (T.childAttachPoints v).Finite ∧ T.chartBasePoint v ∈ 𝒜.chartTarget (T.chartIndex v) ∧
    |(T.limitRescalingLinear 𝒟 v).det| * ((𝒟.metric T.configuration.time).frame (T.chartIndex v)).volumeDensity (T.chartBasePoint v) = 1) ∧
  (∀ v w, T.DescendsFrom v w → T.basePoint v = T.basePoint w ∧ T.chartIndex v = T.chartIndex w) ∧
  ∀ x ∈ S, ∃ v₀, T.parent v₀ = none ∧ T.basePoint v₀ = x ∧ ∀ v, T.basePoint v = x → T.DescendsFrom v v₀)
def BubbleTreeNeckConvergence : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V (ThickeningChoice.numWords p)) (T : BubbleTree B (ThickeningChoice.numWords p) k) (S : Finset X) (g : ι → FiniteAtlas.LocalFamily 𝒜 (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (zv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace) (lam : Fin (BubbleTree.numVertices T) → ι → ℝ) (gv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace → GaugeAmbientAlgebra r s), BubbleTreeConvergence (l : Filter ι) hB 𝒟 p z T S g m zv lam gv →
  (∀ v,
  TendstoGaugedAffinePullback (l : Filter ι) (coordinatePotentialSeq 𝒟 z (T.chartIndex v)) (zv v) (lam v) (T.rescalingLinearSeq 𝒟 z zv v) (gv v) (T.childAttachPoints v)ᶜ (T.bubble v).potential ∧
  NeckPointwiseDecay (l : Filter ι) (fun n x => ‖fieldStrength Frame.flat (coordinatePotentialSeq 𝒟 z (T.chartIndex v) n) x‖) (zv v) (lam v)
    (parentScale T.parent lam v) ∧
  (∀ u, T.parent v = some u → AttachedChart (l : Filter ι) (𝒜.chartTarget (T.chartIndex v)) (coordinatePotentialSeq 𝒟 z (T.chartIndex v)) (zv v) (lam v) (T.rescalingLinearSeq 𝒟 z zv v)
    (T.limitRescalingLinear 𝒟 v) (zv u) (lam u) (T.rescalingLinearSeq 𝒟 z zv u) (T.limitRescalingLinear 𝒟 u) univ (T.attachingPoint v)) ∧
  (T.parent v = none → AttachedChart (l : Filter ι) (𝒜.chartTarget (T.chartIndex v)) (coordinatePotentialSeq 𝒟 z (T.chartIndex v)) (zv v) (lam v) (T.rescalingLinearSeq 𝒟 z zv v)
    (T.limitRescalingLinear 𝒟 v) (fun _ => 0) (fun _ => 1) (fun _ => ContinuousLinearMap.id ℝ RealFourSpace) (ContinuousLinearMap.id ℝ RealFourSpace)
    (𝒜.chartTarget (T.chartIndex v)) (T.attachingPoint v)) ∧
  ∀ a, ContDiffOn ℝ ∞ (coordinatePotential ((𝒟.metric T.configuration.time).frame a) (T.configuration.configuration.potential a)) (𝒜.chartTarget a) ∧ ∃ K' : Set RealFourSpace, K'.Finite ∧
    (∀ w, w ∈ K' ↔ w ∈ 𝒜.chartTarget a ∧ (𝒜.chart a).symm w ∈ S) ∧
    TendstoGaugedAffinePullback (l : Filter ι) (coordinatePotentialSeq 𝒟 z a) (fun _ => 0) (fun _ => 1) (fun _ => ContinuousLinearMap.id ℝ RealFourSpace)
      (fun n => g n a) (𝒜.chartTarget a \ K') (coordinatePotential ((𝒟.metric T.configuration.time).frame a) (T.configuration.configuration.potential a)))
def BubbleTreeEnergyConvergence : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V (ThickeningChoice.numWords p)) (T : BubbleTree B (ThickeningChoice.numWords p) k) (S : Finset X) (g : ι → FiniteAtlas.LocalFamily 𝒜 (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (zv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace) (lam : Fin (BubbleTree.numVertices T) → ι → ℝ) (gv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace → GaugeAmbientAlgebra r s), BubbleTreeConvergence (l : Filter ι) hB 𝒟 p z T S g m zv lam gv →
  (ForestDensityProfiles (l : Filter ι) T.parent T.attachingPoint T.chartBasePoint zv lam (T.rescalingLinearSeq 𝒟 z zv)
    (fun v n => antiSelfDualEnergyDensity (frameSeq 𝒟 z (T.chartIndex v) n) (potentialSeq z (T.chartIndex v) n)) (fun v => (T.bubble v).energyDensity) ∧
  (∀ v (φ : RealFourSpace → ℝ), Continuous φ → HasCompactSupport φ → Tendsto (fun n => ∫ y, φ y *
    (lam v n ^ 4 * antiSelfDualEnergyDensity ((𝒟.metric (z n).time).frame (T.chartIndex v)) ((z n).configuration.potential (T.chartIndex v))
      (rescalingMap ((𝒟.metric (z n).time).frame (T.chartIndex v)) (zv v n) (lam v n) (T.spinFrame v) y))) l
    (𝓝 ((∫ y, φ y * (T.bubble v).energyDensity y) + ∑ c, if T.parent c = some v then T.subtreeEnergy c * φ (T.attachingPoint c) else 0))) ∧
  ∀ v, T.parent v = none → T.subtreeEnergy v = ∑ f, 8 * Real.pi ^ 2 * m (T.basePoint v) f)
def ExistsBubbleTreeNodeGauge : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V (ThickeningChoice.numWords p)) (T : BubbleTree B (ThickeningChoice.numWords p) k) (S : Finset X) (g : ι → FiniteAtlas.LocalFamily 𝒜 (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (zv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace) (lam : Fin (BubbleTree.numVertices T) → ι → ℝ) (gv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace → GaugeAmbientAlgebra r s), BubbleTreeConvergence (l : Filter ι) hB 𝒟 p z T S g m zv lam gv →
  (∃ ι' : Fin T.numVertices → GaugeAmbientAlgebra r s, BubbleTreeNeckGauges (l : Filter ι) 𝒟 z { T with gaugeIdentification := ι' } g zv lam gv)
def BubbleTreeParallelTransportLimit : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V (ThickeningChoice.numWords p)) (T : BubbleTree B (ThickeningChoice.numWords p) k) (S : Finset X) (g : ι → FiniteAtlas.LocalFamily 𝒜 (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (zv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace) (lam : Fin (BubbleTree.numVertices T) → ι → ℝ) (gv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace → GaugeAmbientAlgebra r s), BubbleTreeConvergence (l : Filter ι) hB 𝒟 p z T S g m zv lam gv →
  (BubbleTreeNeckGauges (l : Filter ι) 𝒟 z T g zv lam gv →
  (∀ v u, T.parent v = some u → ∀ (Y Y' θ : ι → RealFourSpace) (μ : ι → ℝ) (Y₀ Y₀' θ₀ : RealFourSpace), ‖θ₀‖ = 1 →
    Tendsto Y l (𝓝 Y₀) → Tendsto Y' l (𝓝 Y₀') → Tendsto θ l (𝓝 θ₀) →
    Tendsto (fun n => μ n / lam v n) l atTop → Tendsto (fun n => μ n / lam u n) l (𝓝 0) →
    (∀ σ : ℝ, 0 ≤ σ → Y₀ + σ • θ₀ ∉ T.childAttachPoints v) → Y₀' ≠ T.attachingPoint v →
    (∀ w ∈ segment ℝ Y₀' (T.attachingPoint v), w ∈ T.childAttachPoints u → w = T.attachingPoint v) →
    (∀ σ : ℝ, 0 ≤ σ → leftRightMulCLM (star (T.spinFrame v).1) (star (T.spinFrame v).2) θ₀ +
      σ • leftRightMulCLM (star (T.spinFrame u).1) (star (T.spinFrame u).2) (Y₀' - T.attachingPoint v) ≠ 0) →
    Tendsto (fun n =>
      let e := (𝒟.metric (z n).time).frame (T.chartIndex v)
      let A := coordinatePotential e ((z n).configuration.potential (T.chartIndex v))
      let y := rescalingMap e (zv v n) (lam v n) (T.spinFrame v) (Y n)
      let w := rescalingMap e y (μ n) (T.spinFrame v) (θ n)
      gv v n (Y n) * segmentParallelTransport A w y * segmentParallelTransport A (rescalingMap e (zv u n) (lam u n) (T.spinFrame u) (Y' n)) w * star (gv u n (Y' n)))
      l (𝓝 ((T.bubble v).transportFromInfinity Y₀ θ₀ * star (T.gaugeIdentification v) * segmentParallelTransport (T.bubble u).potential Y₀' (T.attachingPoint v)))) ∧
  ∀ v, T.parent v = none → ∀ (Y Y' θ : ι → RealFourSpace) (μ : ι → ℝ) (Y₀ Y₀' θ₀ : RealFourSpace), ‖θ₀‖ = 1 →
    Tendsto Y l (𝓝 Y₀) → Tendsto Y' l (𝓝 Y₀') → Tendsto θ l (𝓝 θ₀) →
    Tendsto (fun n => μ n / lam v n) l atTop → Tendsto μ l (𝓝 0) →
    (∀ σ : ℝ, 0 ≤ σ → Y₀ + σ • θ₀ ∉ T.childAttachPoints v) → Y₀' ≠ T.attachingPoint v → Y₀' ∈ 𝒜.chartTarget (T.chartIndex v) →
    (∀ w ∈ segment ℝ Y₀' (T.attachingPoint v), (𝒜.chart (T.chartIndex v)).symm w ∈ S → w = T.attachingPoint v) →
    (∀ σ : ℝ, 0 ≤ σ → (𝒟.metric T.configuration.time).frame (T.chartIndex v) (T.attachingPoint v)
      (leftRightMulCLM (star (T.spinFrame v).1) (star (T.spinFrame v).2) θ₀) + σ • (Y₀' - T.attachingPoint v) ≠ 0) →
    Tendsto (fun n =>
      let e := (𝒟.metric (z n).time).frame (T.chartIndex v)
      let A := coordinatePotential e ((z n).configuration.potential (T.chartIndex v))
      let y := rescalingMap e (zv v n) (lam v n) (T.spinFrame v) (Y n)
      let w := rescalingMap e y (μ n) (T.spinFrame v) (θ n)
      gv v n (Y n) * segmentParallelTransport A w y * segmentParallelTransport A (Y' n) w * star (g n (T.chartIndex v) (Y' n)))
      l (𝓝 ((T.bubble v).transportFromInfinity Y₀ θ₀ * star (T.gaugeIdentification v) *
        segmentParallelTransport (coordinatePotential ((𝒟.metric T.configuration.time).frame (T.chartIndex v)) (T.configuration.configuration.potential (T.chartIndex v))) Y₀' (T.attachingPoint v))))
def ChangeChartsPreservesTreeScales : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V (ThickeningChoice.numWords p)) (T : BubbleTree B (ThickeningChoice.numWords p) k) (S : Finset X) (g : ι → FiniteAtlas.LocalFamily 𝒜 (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (zv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace) (lam : Fin (BubbleTree.numVertices T) → ι → ℝ) (gv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace → GaugeAmbientAlgebra r s), BubbleTreeConvergence (l : Filter ι) hB 𝒟 p z T S g m zv lam gv →
  (∀ ch', T.IsChartAssignment ch' →
  BubbleTreeConvergence (l : Filter ι) hB 𝒟 p z (T.changeCharts ch') S g m (T.changeChartsCentre ch' zv) lam (T.changeChartsGauge 𝒟 z ch' zv lam gv) ∧
  ∀ (u : ι → 𝒜.LocalFamily V) ψ, (∀ᶠ n in (l : Filter ι), B.negativeActionCocycle.IsSection (u n)) →
    TendstoBubbleProfiles (l : Filter ι) 𝒟 z T zv lam gv u ψ →
    TendstoBubbleProfiles (l : Filter ι) 𝒟 z (T.changeCharts ch') (T.changeChartsCentre ch' zv) lam (T.changeChartsGauge 𝒟 z ch' zv lam gv) u ψ)
def ChangeChartsPreservesNodeMaps : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V (ThickeningChoice.numWords p)) (T : BubbleTree B (ThickeningChoice.numWords p) k) (S : Finset X) (g : ι → FiniteAtlas.LocalFamily 𝒜 (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (zv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace) (lam : Fin (BubbleTree.numVertices T) → ι → ℝ) (gv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace → GaugeAmbientAlgebra r s), BubbleTreeConvergence (l : Filter ι) hB 𝒟 p z T S g m zv lam gv →
  (∀ ch', T.IsChartAssignment ch' → BubbleTreeNeckGauges (l : Filter ι) 𝒟 z T g zv lam gv →
  BubbleTreeNeckGauges (l : Filter ι) 𝒟 z (T.changeCharts ch') g (T.changeChartsCentre ch' zv) lam (T.changeChartsGauge 𝒟 z ch' zv lam gv))
def EnergyConcentratesAwayFromBubbleScales : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V (ThickeningChoice.numWords p)) (T : BubbleTree B (ThickeningChoice.numWords p) k) (S : Finset X) (g : ι → FiniteAtlas.LocalFamily 𝒜 (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (zv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace) (lam : Fin (BubbleTree.numVertices T) → ι → ℝ) (gv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace → GaugeAmbientAlgebra r s), BubbleTreeConvergence (l : Filter ι) hB 𝒟 p z T S g m zv lam gv →
  (∀ (l' : Ultrafilter ι), (l' : Filter ι) ≤ l → ∀ (a : Fin 𝒜.numCharts) (y : ι → RealFourSpace) (μ : ι → ℝ) (y₀ : RealFourSpace),
    y₀ ∈ 𝒜.chartTarget a → Tendsto y l' (𝓝 y₀) → (∀ n, 0 < μ n) → Tendsto μ l' (𝓝 0) →
    (∀ v, (𝒜.chart a).symm y₀ = T.basePoint v → Tendsto (fun n => |Real.log (μ n / lam v n)| +
      ‖𝒜.transition a (T.chartIndex v) (y n) - zv v n‖ / lam v n) l' atTop) →
    ∃ (c : ℝ) (w : RealFourSpace), ∀ φ : RealFourSpace → ℝ, Continuous φ → HasCompactSupport φ → Tendsto (fun n => ∫ u, φ u *
      (μ n ^ 4 * antiSelfDualEnergyDensity ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a)
        (rescalingMap ((𝒟.metric (z n).time).frame a) (y n) (μ n) (1, 1) u))) l' (𝓝 (c * φ w)))
def BubbleTreeConvergenceInAllCharts : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V (ThickeningChoice.numWords p)) (T : BubbleTree B (ThickeningChoice.numWords p) k) (S : Finset X) (g : ι → FiniteAtlas.LocalFamily 𝒜 (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (zv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace) (lam : Fin (BubbleTree.numVertices T) → ι → ℝ) (gv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace → GaugeAmbientAlgebra r s), BubbleTreeConvergence (l : Filter ι) hB 𝒟 p z T S g m zv lam gv →
  (BubbleTreeNeckGauges (l : Filter ι) 𝒟 z T g zv lam gv → ∀ χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords,
  (∀ i, (∀ᶠ n in (l : Filter ι), B.negativeActionCocycle.IsSection (χ n i).1) ∧
    TendstoSectionsModGauge (l : Filter ι) S g (fun h w => P.groupAction h w) (fun n => (χ n i).1) (T.baseComponent i).1 ∧
    Tendsto (fun n => (χ n i).2) l (𝓝 (T.baseComponent i).2) ∧
    TendstoBubbleProfiles (l : Filter ι) 𝒟 z T zv lam gv (fun n => (χ n i).1) (T.bubbleComponent i)) →
  ∀ ch', T.IsChartAssignment ch' → ∃ zv' gv', TendstoBubbleTree l hB 𝒟 p z χ (T.changeCharts ch') S g m zv' lam gv')

end MonopoleEquations
