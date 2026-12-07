import MonopoleEquations.NeckSplicingLimits.BubbleTreeConvergenceData
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

def BubbleVertexControl {ι : Type} (l : Filter ι) {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) {k : ℕ}
    (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords) (T : BubbleTree B p.numWords k) (zv : Fin T.numVertices → ι → RealFourSpace) (lam : Fin T.numVertices → ι → ℝ)
    (v : Fin T.numVertices) : Prop :=
  ∃ C K R j, ball (T.chartBasePoint v) R ⊆ 𝒜.chartTarget (T.chartIndex v) ∧
    ControlledFamilyOnBall l C K (frameSeq 𝒟 z (T.chartIndex v)) (potentialSeq z (T.chartIndex v)) j (T.chartBasePoint v) R ((𝒟.metric T.configuration.time).frame (T.chartIndex v)) ∧
    (∀ᶠ n in l, ∀ i, DomainSectionControl P K (frameSeq 𝒟 z (T.chartIndex v) n) (potentialSeq z (T.chartIndex v) n) (ball (T.chartBasePoint v) R) (j n)
      ((𝒟.metric (z n).time).wordValue p.shift (z n).configuration (p.word i) (T.chartIndex v))) ∧
    NeckPointwiseDecay l (fun n x => √(j n 0 x)) (zv v) (lam v) (parentScale T.parent lam v) ∧
    RescaledWeightedBoundedAwayFrom l (frameSeq 𝒟 z (T.chartIndex v)) j (zv v) (lam v) (T.spinFrame v) (T.childAttachPoints v)

structure LinearizedBubbleTreeHypotheses [MeasurableSpace X] {ι : Type} (l : Filter ι) {B : LiftedPrincipalBundle P 𝒜} (hB : GaugeEquivalentOffFinite B B)
    (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) {k : ℕ} (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords)
    (T : BubbleTree B p.numWords k) (S : Finset X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ)
    (zv : Fin T.numVertices → ι → RealFourSpace) (lam : Fin T.numVertices → ι → ℝ) (gv : Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s) (κ : ℝ) : Prop where
  thickening_isAdmissible : p.IsAdmissible B
  isJetBoundedFamily : BoundedSolutionFamily l 𝒟 p κ (fun _ => ⟨B, hB⟩) z
  isSolutionFamilyLimit : IsSolutionFamilyLimit l 𝒟 p (fun _ => ⟨B, hB⟩) z T.bundle T.configuration S g m
  bubbleTreeConvergence : BubbleTreeConvergence l hB 𝒟 p z T S g m zv lam gv
  bubbleVertexControl : ∀ v, BubbleVertexControl l 𝒟 p z T zv lam v
  isBlockwiseSurjective : p.IsBlockwiseSurjective (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration

def IsBoundedChiralAdjointFamily [MeasurableSpace X] {ι : Type} (l : Filter ι) {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V)
    (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords) (ξ : ι → ThickenedTargetSpace 𝒜 V p.numWords) : Prop :=
  ∀ᶠ n in l, ξ n ∈ p.chiralAdjointSolutionSet (𝒟.metric (z n).time) (z n).configuration ∧ ThickeningChoice.spinorParameterInner (𝒟.metric (z n).time) (ξ n) (ξ n) ≤ 1

structure IsProfileLimit [MeasurableSpace X] {ι : Type} (l : Filter ι) {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V)
    {k : ℕ} (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords) (T : BubbleTree B p.numWords k) (S : Finset X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s))
    (zv : Fin T.numVertices → ι → RealFourSpace) (lam : Fin T.numVertices → ι → ℝ) (gv : Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s)
    (ξ : ι → ThickenedTargetSpace 𝒜 V p.numWords) (ξ' : ThickenedTargetSpace 𝒜 V p.numWords) (ψ : Fin T.numVertices → RealFourSpace → V) : Prop where
  isBoundedChiralAdjointFamily : IsBoundedChiralAdjointFamily l 𝒟 p z ξ
  mem_chiralAdjointSolutionSet : ξ' ∈ p.chiralAdjointSolutionSet (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration ∧ ∀ v, ψ v ∈ (T.bubble v).chiralAdjointL2Kernel P
  tendsto_base : TendstoSectionsModGauge l S g (fun h w => P.groupAction h w) (fun n => (ξ n).1) ξ'.1 ∧ Tendsto (fun n => (ξ n).2) l (𝓝 ξ'.2)
  tendstoBubbleProfiles : TendstoBubbleProfiles l 𝒟 z T zv lam gv (fun n => (ξ n).1) ψ

abbrev ThickenedDeformationTargetSpace (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) (N : ℕ) := 𝒜.LocalFamily (DeformationTargetFiber r s V) × StandardInnerSpace N × StandardInnerSpace N
section
variable [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} (p : ThickeningChoice 𝒜 r s V) (M : CompatibleMetric B) (c : Configuration 𝒜 r s V)
def CompatibleMetric.spinorBlockInner {N : ℕ} (ϖ ϖ' : ThickenedDeformationTargetSpace 𝒜 r s V N) : ℝ :=
  M.l2Inner (fun a x => (ϖ.1 a x).fst) (fun a x => (ϖ'.1 a x).fst) + ⟪ϖ.2.1, ϖ'.2.1⟫
def CompatibleMetric.formBlockInner {N : ℕ} (ϖ ϖ' : ThickenedDeformationTargetSpace 𝒜 r s V N) : ℝ :=
  M.l2Inner (fun a x => (ϖ.1 a x).snd) (fun a x => (ϖ'.1 a x).snd) + ⟪ϖ.2.2, ϖ'.2.2⟫
def CompatibleMetric.l2OneNormSq (A : Fin 𝒜.numCharts → GaugePotential r s) (u : 𝒜.LocalFamily (DeformationDomainFiber r s V)) : ℝ := M.l2NormSq u + M.l2NormSq (M.localCovariantDeriv A u)
def ThickeningChoice.thickenedAdjointOperator (ϖ : ThickenedDeformationTargetSpace 𝒜 r s V p.numWords) : 𝒜.LocalFamily (DeformationDomainFiber r s V) := fun a x =>
  P.adjointChiralCodiffOperator (M.frame a) (c.potential a) (ϖ.1 a) x - orthogonalSumMk (p.wordCombination M c ϖ.2.1 a x).fst (p.wordCombination M c ϖ.2.2 a x).snd
def ThickeningChoice.thickenedAdjointKernel : Set (ThickenedDeformationTargetSpace 𝒜 r s V p.numWords) := {ϖ | ϖ.1 ∈ B.negativeFieldCocycle.smoothSections ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a, p.thickenedAdjointOperator M c ϖ a x = 0}
def ThickeningChoice.spinorWordProjection (u : 𝒜.LocalFamily (DeformationDomainFiber r s V)) (i : Fin p.numWords) : ℝ :=
  M.l2Inner (fun a x => (u a x).fst) fun a x => (M.wordValue p.shift c (p.word i) a x).fst
def ThickeningChoice.formWordProjection (u : 𝒜.LocalFamily (DeformationDomainFiber r s V)) (i : Fin p.numWords) : ℝ :=
  M.l2Inner (fun a x => (u a x).snd) fun a x => (M.wordValue p.shift c (p.word i) a x).snd
def ThickeningChoice.IsApproximateKernelElement (η : ℝ) (ϖ : ThickenedDeformationTargetSpace 𝒜 r s V p.numWords) : Prop :=
  ϖ.1 ∈ B.negativeFieldCocycle.smoothSections ∧ ∀ u ∈ B.positiveFieldCocycle.smoothSections, M.l2Inner (p.thickenedAdjointOperator M c ϖ) u ^ 2 ≤ η ^ 2 * M.l2OneNormSq c.potential u
end
def TwoChartConnection.l2AdjointKernel (v : TwoChartConnection r s) (P : QuaternionicRepresentation r s V) : Set (RealFourSpace → DeformationTargetFiber r s V) := {ψ | ContDiff ℝ ∞ ψ ∧
  (∀ y, P.adjointChiralCodiffOperator Frame.flat v.potential ψ y = 0) ∧ Integrable fun y => ‖ψ y‖ ^ 2}

def SymmetricFormOrthonormalFamilies : Prop := ∀ (E : Type) [AddCommGroup E] [Module ℝ E] (K : Submodule ℝ E) (β : E → E → ℝ),
  (∀ u ∈ K, ∀ v ∈ K, β u v = β v u ∧ ∀ w ∈ K, ∀ c : ℝ, β (u + c • v) w = β u w + c * β v w) →
  (∀ (J : Type) [Fintype J] [DecidableEq J] (w : J → E) (η : ℝ), (∀ j, w j ∈ K) →
    (∀ i j, |β (w i) (w j) - if i = j then 1 else 0| ≤ η) → η * Fintype.card J < 1 → LinearIndependent ℝ w) ∧
  ((∀ u ∈ K, 0 ≤ β u u ∧ (β u u = 0 → u = 0)) →
    (∃ w : Fin (Module.finrank ℝ K) → E, (∀ j, w j ∈ K) ∧ ∀ i j, β (w i) (w j) = if i = j then 1 else 0) ∧
    ∀ (k : ℕ) (w : Fin k → E), (∀ j, w j ∈ K) → (∀ i j, β (w i) (w j) = if i = j then 1 else 0) →
      (∀ u ∈ K, ∃ c : Fin k → ℝ, u = ∑ i, c i • w i) ∨
      ∃ w' : Fin (k + 1) → E, (∀ j, w' j ∈ K) ∧ ∀ i j, β (w' i) (w' j) = if i = j then 1 else 0)

def IntegralLimitWithAtoms : Prop := ForallSmoothMetricPath fun _ _ _ _ _ _ X _ _ _ _ 𝒜 _ M => ∀ (ι : Type) (l : Ultrafilter ι) (tn : ι → ℝ)
  (t' : ℝ) (S : Finset X) (f : ι → 𝒜.LocalFamily ℝ) (f' : 𝒜.LocalFamily ℝ), Tendsto tn l (𝓝 t') → 𝒜.IsContinuous f' →
  (∀ᶠ n in (l : Filter ι), 𝒜.IsContinuous (f n)) →
  (∀ a, ∀ K ⊆ 𝒜.chartTargetOver (↑S)ᶜ a, IsCompact K → TendstoUniformlyOn (fun n => f n a) (f' a) l K) →
  (∀ c : X → ℝ, (∀ q ∈ S, ∃ a, q ∈ (𝒜.chart a).source ∧ MassConcentratesAt (l : Filter ι)
      (fun n x => f n a x * ((M (tn n)).frame a).volumeDensity x) (fun _ => 𝒜.chart a q) (fun _ => 1) (c q)) →
    Tendsto (fun n => (M (tn n)).frameGeometry.integral (f n)) l (𝓝 ((M t').frameGeometry.integral f' + ∑ q ∈ S, c q))) ∧
  ((∀ᶠ n in (l : Filter ι), ∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 ≤ f n a x) →
    Tendsto (fun n => (M (tn n)).frameGeometry.integral (f n)) l (𝓝 ((M t').frameGeometry.integral f')) →
    ∀ q ∈ S, ∀ a, q ∈ (𝒜.chart a).source → MassConcentratesAt (l : Filter ι)
      (fun n x => f n a x * ((M (tn n)).frame a).volumeDensity x) (fun _ => 𝒜.chart a q) (fun _ => 1) 0)

def ThickenedAdjointAlternative : Prop := ForallMetric fun r s V _ _ _ _ _ _ _ _ 𝒜 B M => ∀ (p : ThickeningChoice 𝒜 r s V) (c : Configuration 𝒜 r s V),
  p.IsAdmissible B → M.IsSmoothConfigurationSection c → FiniteDimensional ℝ (Submodule.span ℝ (p.thickenedAdjointKernel M c)) ∧
  FiniteDimensional ℝ (Submodule.span ℝ (p.gaugeDifferentialKernel M c)) ∧
  ∀ ϖ : ThickenedDeformationTargetSpace 𝒜 r s V p.numWords, ϖ.1 ∈ B.negativeFieldCocycle.smoothSections → ∃ ϖ₀ ∈ p.thickenedAdjointKernel M c, ∃ u ∈ B.positiveFieldCocycle.smoothSections,
    𝒜.EqOnTargets (ϖ - ϖ₀).1 (M.localDeformationOperator c.potential u) ∧ ∀ i, (ϖ - ϖ₀).2.1 i = -p.spinorWordProjection M c u i ∧ (ϖ - ϖ₀).2.2 i = -p.formWordProjection M c u i

def ExistsBubbleCutoff : Prop := ∀ K : Set RealFourSpace, K.Finite → ∃ C : ℝ, ∀ f : RealFourSpace → ℝ, Integrable f → (∀ y, 0 ≤ f y) →
  ∀ η > 0, ∃ β : RealFourSpace → ℝ, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ Kᶜ ∧ (∀ y, 0 ≤ β y ∧ β y ≤ 1) ∧
    (∫ y, ‖fderiv ℝ β y‖ ^ 4) ≤ C ∧ (∫ y in {y | β y = 1}ᶜ ∪ tsupport (fderiv ℝ β), f y) ≤ η

def ThickeningTermsVanishOnBubbles : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V (ThickeningChoice.numWords p)) (T : BubbleTree B (ThickeningChoice.numWords p) k) (S : Finset X) (g : ι → FiniteAtlas.LocalFamily 𝒜 (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (zv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace) (lam : Fin (BubbleTree.numVertices T) → ι → ℝ) (gv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace → GaugeAmbientAlgebra r s) (κ : ℝ), LinearizedBubbleTreeHypotheses (l : Filter ι) hB 𝒟 p z T S g m zv lam gv κ →
  ∀ v (γ : ι → StandardInnerSpace p.numWords), (∀ᶠ n in (l : Filter ι), ‖γ n‖ ≤ 1) →
  TendstoSmoothLocally (l : Filter ι) (T.childAttachPoints v)ᶜ (fun n y => lam v n ^ 3 • P.positiveAction ((T.spinFrame v).1, (T.spinFrame v).2, gv v n y)
    (p.wordCombination (𝒟.metric (z n).time) (z n).configuration (γ n) (T.chartIndex v)
      (rescalingMap ((𝒟.metric (z n).time).frame (T.chartIndex v)) (zv v n) (lam v n) (T.spinFrame v) y)).fst) fun _ => 0
def CokernelFamilyConvergesOnBase : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V (ThickeningChoice.numWords p)) (T : BubbleTree B (ThickeningChoice.numWords p) k) (S : Finset X) (g : ι → FiniteAtlas.LocalFamily 𝒜 (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (zv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace) (lam : Fin (BubbleTree.numVertices T) → ι → ℝ) (gv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace → GaugeAmbientAlgebra r s) (κ : ℝ), LinearizedBubbleTreeHypotheses (l : Filter ι) hB 𝒟 p z T S g m zv lam gv κ →
  ∀ ξ, IsBoundedChiralAdjointFamily (l : Filter ι) 𝒟 p z ξ → ∃ ξ' ∈ p.chiralAdjointSolutionSet (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration,
  TendstoSectionsModGauge (l : Filter ι) S g (fun h w => P.groupAction h w) (fun n => (ξ n).1) ξ'.1 ∧
    Tendsto (fun n => (ξ n).2) l (𝓝 ξ'.2)
def CokernelFamilyConvergesOnBubbles : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V (ThickeningChoice.numWords p)) (T : BubbleTree B (ThickeningChoice.numWords p) k) (S : Finset X) (g : ι → FiniteAtlas.LocalFamily 𝒜 (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (zv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace) (lam : Fin (BubbleTree.numVertices T) → ι → ℝ) (gv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace → GaugeAmbientAlgebra r s) (κ : ℝ), LinearizedBubbleTreeHypotheses (l : Filter ι) hB 𝒟 p z T S g m zv lam gv κ →
  ∀ ξ, IsBoundedChiralAdjointFamily (l : Filter ι) 𝒟 p z ξ → ∃ ψ : Fin T.numVertices → RealFourSpace → V,
  (∀ v, ψ v ∈ (T.bubble v).chiralAdjointL2Kernel P) ∧ TendstoBubbleProfiles (l : Filter ι) 𝒟 z T zv lam gv (fun n => (ξ n).1) ψ
def CokernelFamilyNeckBound : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V (ThickeningChoice.numWords p)) (T : BubbleTree B (ThickeningChoice.numWords p) k) (S : Finset X) (g : ι → FiniteAtlas.LocalFamily 𝒜 (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (zv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace) (lam : Fin (BubbleTree.numVertices T) → ι → ℝ) (gv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace → GaugeAmbientAlgebra r s) (κ : ℝ), LinearizedBubbleTreeHypotheses (l : Filter ι) hB 𝒟 p z T S g m zv lam gv κ →
  ∀ ξ ξ' ψ, IsProfileLimit (l : Filter ι) 𝒟 p z T S g zv lam gv ξ ξ' ψ → ∀ v,
  NeckPointwiseDecay (l : Filter ι) (fun n x => ‖(ξ n).1 (T.chartIndex v) x‖) (zv v) (lam v) (parentScale T.parent lam v)
def CokernelInnerConvergesToSum : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V (ThickeningChoice.numWords p)) (T : BubbleTree B (ThickeningChoice.numWords p) k) (S : Finset X) (g : ι → FiniteAtlas.LocalFamily 𝒜 (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (zv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace) (lam : Fin (BubbleTree.numVertices T) → ι → ℝ) (gv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace → GaugeAmbientAlgebra r s) (κ : ℝ), LinearizedBubbleTreeHypotheses (l : Filter ι) hB 𝒟 p z T S g m zv lam gv κ →
  ∀ ξ ξ' ψ ξ₂ ξ₂' ψ₂, IsProfileLimit (l : Filter ι) 𝒟 p z T S g zv lam gv ξ ξ' ψ →
  IsProfileLimit (l : Filter ι) 𝒟 p z T S g zv lam gv ξ₂ ξ₂' ψ₂ →
  Tendsto (fun n => ThickeningChoice.spinorParameterInner (𝒟.metric (z n).time) (ξ n) (ξ₂ n)) l
    (𝓝 (ThickeningChoice.spinorParameterInner (T.bundle.metric 𝒟.metric T.configuration.time) ξ' ξ₂' + ∑ v, ∫ y, ⟪ψ v y, ψ₂ v y⟫))
def SectionInnerCokernelConverges : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V (ThickeningChoice.numWords p)) (T : BubbleTree B (ThickeningChoice.numWords p) k) (S : Finset X) (g : ι → FiniteAtlas.LocalFamily 𝒜 (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (zv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace) (lam : Fin (BubbleTree.numVertices T) → ι → ℝ) (gv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace → GaugeAmbientAlgebra r s) (κ : ℝ), LinearizedBubbleTreeHypotheses (l : Filter ι) hB 𝒟 p z T S g m zv lam gv κ →
  ∀ ξ ξ' ψ, IsProfileLimit (l : Filter ι) 𝒟 p z T S g zv lam gv ξ ξ' ψ →
  Tendsto (fun n => ThickeningChoice.spinorParameterInner (𝒟.metric (z n).time) ((z n).stabilizedSection 𝒟.metric) (ξ n)) l
    (𝓝 (ThickeningChoice.spinorParameterInner (T.bundle.metric 𝒟.metric T.configuration.time) (T.configuration.stabilizedSection (T.bundle.metric 𝒟.metric)) ξ'))
def UniformEllipticEstimate : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V (ThickeningChoice.numWords p)) (T : BubbleTree B (ThickeningChoice.numWords p) k) (S : Finset X) (g : ι → FiniteAtlas.LocalFamily 𝒜 (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (zv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace) (lam : Fin (BubbleTree.numVertices T) → ι → ℝ) (gv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace → GaugeAmbientAlgebra r s) (κ : ℝ), LinearizedBubbleTreeHypotheses (l : Filter ι) hB 𝒟 p z T S g m zv lam gv κ →
  ∃ C : ℝ, ∀ᶠ n in (l : Filter ι), ∀ u ∈ B.positiveFieldCocycle.smoothSections,
  (𝒟.metric (z n).time).l2OneNormSq (z n).configuration.potential u ≤ C * ((𝒟.metric (z n).time).l2NormSq ((𝒟.metric (z n).time).localDeformationOperator (z n).configuration.potential u) +
    ∑ i, (p.spinorWordProjection (𝒟.metric (z n).time) (z n).configuration u i ^ 2 + p.formWordProjection (𝒟.metric (z n).time) (z n).configuration u i ^ 2))
def ApproxKernelNearKernel : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V (ThickeningChoice.numWords p)) (T : BubbleTree B (ThickeningChoice.numWords p) k) (S : Finset X) (g : ι → FiniteAtlas.LocalFamily 𝒜 (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (zv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace) (lam : Fin (BubbleTree.numVertices T) → ι → ℝ) (gv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace → GaugeAmbientAlgebra r s) (κ : ℝ), LinearizedBubbleTreeHypotheses (l : Filter ι) hB 𝒟 p z T S g m zv lam gv κ →
  ∃ C : ℝ, ∀ᶠ n in (l : Filter ι), ∀ η ϖ, p.IsApproximateKernelElement (𝒟.metric (z n).time) (z n).configuration η ϖ →
  ∃ ϖ₀ ∈ p.thickenedAdjointKernel (𝒟.metric (z n).time) (z n).configuration,
    (𝒟.metric (z n).time).spinorBlockInner (ϖ - ϖ₀) (ϖ - ϖ₀) + (𝒟.metric (z n).time).formBlockInner (ϖ - ϖ₀) (ϖ - ϖ₀) ≤ C * η ^ 2
def BaseKernelTransplantExists : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V (ThickeningChoice.numWords p)) (T : BubbleTree B (ThickeningChoice.numWords p) k) (S : Finset X) (g : ι → FiniteAtlas.LocalFamily 𝒜 (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (zv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace) (lam : Fin (BubbleTree.numVertices T) → ι → ℝ) (gv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace → GaugeAmbientAlgebra r s) (κ : ℝ), LinearizedBubbleTreeHypotheses (l : Filter ι) hB 𝒟 p z T S g m zv lam gv κ →
  ∀ (J : Type) [Fintype J] (ϖ' : J → ThickenedDeformationTargetSpace 𝒜 r s V p.numWords),
  (∀ j, ϖ' j ∈ p.thickenedAdjointKernel (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration) → ∀ η > 0, ∃ O : Set X, IsOpen O ∧ ↑S ⊆ O ∧
  ∀ᶠ n in (l : Filter ι), ∃ ϖ : J → ThickenedDeformationTargetSpace 𝒜 r s V p.numWords,
    (∀ j, p.IsApproximateKernelElement (𝒟.metric (z n).time) (z n).configuration η (ϖ j) ∧ 𝒜.VanishesOn O (ϖ j).1) ∧ ∀ i j,
    |(𝒟.metric (z n).time).spinorBlockInner (ϖ i) (ϖ j) - (T.bundle.metric 𝒟.metric T.configuration.time).spinorBlockInner (ϖ' i) (ϖ' j)| ≤ η ∧
    |(𝒟.metric (z n).time).formBlockInner (ϖ i) (ϖ j) - (T.bundle.metric 𝒟.metric T.configuration.time).formBlockInner (ϖ' i) (ϖ' j)| ≤ η
def BubbleKernelTransplantExists : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V (ThickeningChoice.numWords p)) (T : BubbleTree B (ThickeningChoice.numWords p) k) (S : Finset X) (g : ι → FiniteAtlas.LocalFamily 𝒜 (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (zv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace) (lam : Fin (BubbleTree.numVertices T) → ι → ℝ) (gv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace → GaugeAmbientAlgebra r s) (κ : ℝ), LinearizedBubbleTreeHypotheses (l : Filter ι) hB 𝒟 p z T S g m zv lam gv κ →
  ∀ v (J : Type) [Fintype J] (ψ : J → RealFourSpace → DeformationTargetFiber r s V),
  (∀ j, ψ j ∈ (T.bubble v).l2AdjointKernel P) → ∀ η > 0, ∃ Q ⊆ (T.childAttachPoints v)ᶜ, IsCompact Q ∧
  ∀ᶠ n in (l : Filter ι), ∃ σ : J → 𝒜.LocalFamily (DeformationTargetFiber r s V),
    (∀ j, p.IsApproximateKernelElement (𝒟.metric (z n).time) (z n).configuration η (σ j, 0, 0) ∧ 𝒜.VanishesOn ((𝒜.chart (T.chartIndex v)).symm ''
      (rescalingMap ((𝒟.metric (z n).time).frame (T.chartIndex v)) (zv v n) (lam v n) (T.spinFrame v) '' Q))ᶜ (σ j)) ∧ ∀ i j,
    |(𝒟.metric (z n).time).spinorBlockInner (N := p.numWords) (σ i, 0, 0) (σ j, 0, 0) - ∫ y, ⟪(ψ i y).fst, (ψ j y).fst⟫| ≤ η ∧
    |(𝒟.metric (z n).time).formBlockInner (N := p.numWords) (σ i, 0, 0) (σ j, 0, 0) - ∫ y, ⟪(ψ i y).snd, (ψ j y).snd⟫| ≤ η
def ApproxKernelGluingExists : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V (ThickeningChoice.numWords p)) (T : BubbleTree B (ThickeningChoice.numWords p) k) (S : Finset X) (g : ι → FiniteAtlas.LocalFamily 𝒜 (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (zv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace) (lam : Fin (BubbleTree.numVertices T) → ι → ℝ) (gv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace → GaugeAmbientAlgebra r s) (κ : ℝ), LinearizedBubbleTreeHypotheses (l : Filter ι) hB 𝒟 p z T S g m zv lam gv κ →
  ∀ (J : Type) [Fintype J] (ϖ' : J → ThickenedDeformationTargetSpace 𝒜 r s V p.numWords)
  (ψ : J → Fin T.numVertices → RealFourSpace → DeformationTargetFiber r s V), (∀ j, ϖ' j ∈ p.thickenedAdjointKernel (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration) →
  (∀ j v, ψ j v ∈ (T.bubble v).l2AdjointKernel P) → ∀ η > 0, ∀ᶠ n in (l : Filter ι), ∃ ϖ : J → ThickenedDeformationTargetSpace 𝒜 r s V p.numWords,
    (∀ j, p.IsApproximateKernelElement (𝒟.metric (z n).time) (z n).configuration η (ϖ j)) ∧ ∀ i j,
    |(𝒟.metric (z n).time).spinorBlockInner (ϖ i) (ϖ j) - ((T.bundle.metric 𝒟.metric T.configuration.time).spinorBlockInner (ϖ' i) (ϖ' j) +
      ∑ v, ∫ y, ⟪(ψ i v y).fst, (ψ j v y).fst⟫)| ≤ η ∧
    |(𝒟.metric (z n).time).formBlockInner (ϖ i) (ϖ j) - ((T.bundle.metric 𝒟.metric T.configuration.time).formBlockInner (ϖ' i) (ϖ' j) +
      ∑ v, ∫ y, ⟪(ψ i v y).snd, (ψ j v y).snd⟫)| ≤ η
def LimitKernelApproximatedByKernel : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V (ThickeningChoice.numWords p)) (T : BubbleTree B (ThickeningChoice.numWords p) k) (S : Finset X) (g : ι → FiniteAtlas.LocalFamily 𝒜 (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (zv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace) (lam : Fin (BubbleTree.numVertices T) → ι → ℝ) (gv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace → GaugeAmbientAlgebra r s) (κ : ℝ), LinearizedBubbleTreeHypotheses (l : Filter ι) hB 𝒟 p z T S g m zv lam gv κ →
  ∀ (J : Type) [Fintype J] (ϖ' : J → ThickenedDeformationTargetSpace 𝒜 r s V p.numWords)
  (ψ : J → Fin T.numVertices → RealFourSpace → DeformationTargetFiber r s V), (∀ j, ϖ' j ∈ p.thickenedAdjointKernel (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration) →
  (∀ j v, ψ j v ∈ (T.bubble v).l2AdjointKernel P) → ∀ η > 0, ∀ᶠ n in (l : Filter ι), ∃ ϖ : J → ThickenedDeformationTargetSpace 𝒜 r s V p.numWords,
    (∀ j, ϖ j ∈ p.thickenedAdjointKernel (𝒟.metric (z n).time) (z n).configuration) ∧ ∀ i j,
    |(𝒟.metric (z n).time).spinorBlockInner (ϖ i) (ϖ j) - ((T.bundle.metric 𝒟.metric T.configuration.time).spinorBlockInner (ϖ' i) (ϖ' j) +
      ∑ v, ∫ y, ⟪(ψ i v y).fst, (ψ j v y).fst⟫)| ≤ η ∧
    |(𝒟.metric (z n).time).formBlockInner (ϖ i) (ϖ j) - ((T.bundle.metric 𝒟.metric T.configuration.time).formBlockInner (ϖ' i) (ϖ' j) +
      ∑ v, ∫ y, ⟪(ψ i v y).snd, (ψ j v y).snd⟫)| ≤ η
def LimitCokernelSpannedByFrame : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V (ThickeningChoice.numWords p)) (T : BubbleTree B (ThickeningChoice.numWords p) k) (S : Finset X) (g : ι → FiniteAtlas.LocalFamily 𝒜 (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (zv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace) (lam : Fin (BubbleTree.numVertices T) → ι → ℝ) (gv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace → GaugeAmbientAlgebra r s) (κ : ℝ), LinearizedBubbleTreeHypotheses (l : Filter ι) hB 𝒟 p z T S g m zv lam gv κ →
  ∀ χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords,
  (∀ᶠ n in (l : Filter ι), p.IsOrthonormalSolutionBasis (𝒟.metric (z n).time) (z n).configuration (χ n)) →
  (∀ i, T.baseComponent i ∈ p.chiralAdjointSolutionSet (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration ∧ ∀ v, T.bubbleComponent i v ∈ (T.bubble v).chiralAdjointL2Kernel P) →
  (∀ i j, T.componentInner 𝒟.metric i j = if i = j then 1 else 0) →
  ∀ ξ ∈ p.chiralAdjointSolutionSet (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration, ∀ ψ : Fin T.numVertices → RealFourSpace → V, (∀ v, ψ v ∈ (T.bubble v).chiralAdjointL2Kernel P) →
    ∃ c : Fin k → ℝ, ξ = ∑ i, c i • T.baseComponent i ∧ ∀ v, ψ v = ∑ i, c i • T.bubbleComponent i v
def LimitDimSumLe : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ι : Type) (l : Ultrafilter ι) (k : ℕ) (z : ι → StabilizedConfiguration 𝒜 r s V (ThickeningChoice.numWords p)) (T : BubbleTree B (ThickeningChoice.numWords p) k) (S : Finset X) (g : ι → FiniteAtlas.LocalFamily 𝒜 (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (zv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace) (lam : Fin (BubbleTree.numVertices T) → ι → ℝ) (gv : Fin (BubbleTree.numVertices T) → ι → RealFourSpace → GaugeAmbientAlgebra r s) (κ : ℝ), LinearizedBubbleTreeHypotheses (l : Filter ι) hB 𝒟 p z T S g m zv lam gv κ →
  ∀ d : ℕ, (∀ᶠ n in (l : Filter ι), p.finrankSpan (𝒟.metric (z n).time) (z n).configuration = d) →
  p.finrankSpan (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration + ∑ v, (T.bubble v).codiffSelfDualKernelDim ≤ d

def BaseLimitInRegion : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ _ 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (b ε c : ℝ),
  IsGoodThickening 𝒟 p b ε → c < ε ^ 2 → ∀ (ι : Type) (l : Ultrafilter ι) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords),
  (∀ᶠ n in (l : Filter ι), MemThickenedRegion 𝒟 p b ε ⟨B, hB⟩ (z n) ∧ (z n).time ∈ Icc (0 : ℝ) 1 ∧ (z n).normSq 𝒟.metric ≤ c) →
  ∃ (κ : ℝ) (B' : B.EquivalentOffFinite) (z' : StabilizedConfiguration 𝒜 r s V p.numWords) (S : Finset X) (g : _) (m : _),
    BoundedSolutionFamily (l : Filter ι) 𝒟 p κ (fun _ => ⟨B, hB⟩) z ∧ (∀ᶠ n in (l : Filter ι), IsBoundedSolution 𝒟 p κ ⟨B, hB⟩ (z n)) ∧
    IsSolutionFamilyLimit l 𝒟 p (fun _ => ⟨B, hB⟩) z B' z' S g m ∧ MemThickenedRegion 𝒟 p b ε B' z' ∧ z'.time ∈ Icc (0 : ℝ) 1 ∧
    (S.Nonempty → TopologicalChargeGT 𝒟 B' z'.time z'.configuration.potential)

def BubbleTreeExtractionExists : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ _ 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (κ : ℝ)
  (ι : Type) (l : Ultrafilter ι) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords) (B' : B.EquivalentOffFinite) (z' : StabilizedConfiguration 𝒜 r s V p.numWords) (S : Finset X)
  (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ) (k : ℕ), HasLocalUniformControl 𝒟 p (IsBoundedSolution 𝒟 p κ) →
  (∀ᶠ n in (l : Filter ι), IsBoundedSolution 𝒟 p κ ⟨B, hB⟩ (z n)) → IsSolutionFamilyLimit l 𝒟 p (fun _ => ⟨B, hB⟩) z B' z' S g m →
  ∃ (T : BubbleTree B p.numWords k) (zv : Fin T.numVertices → ι → RealFourSpace) (lam : Fin T.numVertices → ι → ℝ) (gv : Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s),
    T.bundle = B' ∧ T.configuration = z' ∧ BubbleTreeConvergence (l : Filter ι) hB 𝒟 p z T S g m zv lam gv ∧
    (∀ v, BubbleVertexControl (l : Filter ι) 𝒟 p z T zv lam v) ∧ T.IsNormalized ∧
    ∀ v, 8 * Real.pi ^ 2 ≤ (T.bubble v).energy ∨ ((∀ y, (T.bubble v).energyDensity y = 0) ∧
      ∃ c c', c ≠ c' ∧ T.parent c = some v ∧ T.parent c' = some v)

end MonopoleEquations
