import MonopoleEquations.BubbleTreeModels.FlatBubbleBoundedSlope
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeCover
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

structure RootChartFamily (B : LiftedPrincipalBundle P 𝒜) (N q d : ℕ) where
  index : Type
  countable_index : Countable index
  bundle : index → B.EquivalentOffFinite
  numFrameVectors : index → ℕ
  domain : index → Set (StandardInnerSpace (1 + N + d - q))
  configuration : index → StandardInnerSpace (1 + N + d - q) → StabilizedConfiguration 𝒜 r s V N
  frameVectors : ∀ i, StandardInnerSpace (1 + N + d - q) → Fin (numFrameVectors i) → ThickenedTargetSpace 𝒜 V N

structure BubbleChartFamily (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (j : ℕ) where
  index : Type
  countable_index : Countable index
  numSections : index → ℕ
  gauge : index → RealFourSpace → GaugeAmbientAlgebra r s
  domain : index → Set (StandardInnerSpace j)
  connection : index → StandardInnerSpace j → TwoChartConnection r s
  sections : ∀ i, StandardInnerSpace j → Fin (numSections i) → RealFourSpace → V

attribute [instance] RootChartFamily.countable_index BubbleChartFamily.countable_index

structure TreeChartData (B : LiftedPrincipalBundle P 𝒜) (N q : ℕ) where
  rootCharts : ∀ d, RootChartFamily B N q d
  bubbleCharts : ∀ j, Bool → BubbleChartFamily r s V j

variable {B : LiftedPrincipalBundle P 𝒜} {N q : ℕ} (Dt : TreeChartData B N q)

abbrev VertexKind := Option (Σ j : ℕ, Σ e : Bool, (Dt.bubbleCharts j e).index)

namespace VertexKind
variable {Dt}
def dim : VertexKind Dt → ℕ
  | none => 0
  | some ⟨j, _, _⟩ => j
def numSections : VertexKind Dt → ℕ
  | none => 0
  | some ⟨j, e, i⟩ => (Dt.bubbleCharts j e).numSections i
def domain : (κ : VertexKind Dt) → Set (StandardInnerSpace κ.dim)
  | none => univ
  | some ⟨j, e, i⟩ => (Dt.bubbleCharts j e).domain i
def connection : (κ : VertexKind Dt) → StandardInnerSpace κ.dim → TwoChartConnection r s
  | none => fun _ => flatBubble
  | some ⟨j, e, i⟩ => (Dt.bubbleCharts j e).connection i
def kernelBasis : (κ : VertexKind Dt) → StandardInnerSpace κ.dim → Fin κ.numSections → RealFourSpace → V
  | none => fun _ => Fin.elim0
  | some ⟨j, e, i⟩ => (Dt.bubbleCharts j e).sections i
def clutchingMap : VertexKind Dt → RealFourSpace → GaugeAmbientAlgebra r s
  | none => fun _ => 1
  | some ⟨j, e, i⟩ => (Dt.bubbleCharts j e).gauge i
def rotationIndicator : VertexKind Dt → ℕ
  | none => 0
  | some ⟨_, e, _⟩ => if e then 1 else 0
end VertexKind

abbrev TreeCombinatorics := Σ n : ℕ, (Fin n → Option (Fin n)) × (Fin n → Fin 𝒜.numCharts) × (Fin n → Fin n) × (Fin n → Fin 3) ×
  (Fin n → VertexKind Dt)

namespace TreeCombinatorics
variable {Dt}
def numVertices (c : TreeCombinatorics Dt) : ℕ := c.1
def parent (c : TreeCombinatorics Dt) : Fin c.numVertices → Option (Fin c.numVertices) := c.2.1
def chart (c : TreeCombinatorics Dt) : Fin c.numVertices → Fin 𝒜.numCharts := c.2.2.1
def rootAncestor (c : TreeCombinatorics Dt) : Fin c.numVertices → Fin c.numVertices := c.2.2.2.1
def attachingKind (c : TreeCombinatorics Dt) : Fin c.numVertices → Fin 3 := c.2.2.2.2.1
def vertexKind (c : TreeCombinatorics Dt) : Fin c.numVertices → VertexKind Dt := c.2.2.2.2.2
abbrev ParameterCoordinate (c : TreeCombinatorics Dt) (d0 : ℕ) : Type :=
  Fin d0 ⊕ (Σ v : Fin c.numVertices, Fin (c.vertexKind v).dim) ⊕ (Σ v : {v : Fin c.numVertices // c.attachingKind v = 0}, Fin 4)
end TreeCombinatorics

abbrev CoverIndex (k : ℕ) := Σ c : TreeCombinatorics Dt, Σ dT : ℕ, Σ i0 : (Dt.rootCharts dT).index,
  (Fin k ≃ (Fin ((Dt.rootCharts dT).numFrameVectors i0) ⊕ Σ v : Fin c.numVertices, Fin (c.vertexKind v).numSections))

def coordSelection {a b : ℕ} (σ : Fin a → Fin b) : StandardInnerSpace b →L[ℝ] StandardInnerSpace a := LinearMap.toContinuousLinearMap
  { toFun := fun x => WithLp.toLp 2 fun j => x (σ j)
    map_add' := fun x y => by ext; simp
    map_smul' := fun c x => by ext; simp }
@[simp] theorem coordinateSelection_apply {a b : ℕ} (σ : Fin a → Fin b) (x : StandardInnerSpace b) (j : Fin a) : coordSelection σ x j = x (σ j) := rfl

namespace CoverIndex
variable {Dt} {k : ℕ} (ix : CoverIndex Dt k)
abbrev combinatorics : TreeCombinatorics Dt := ix.1
abbrev rootDim : ℕ := ix.2.1
abbrev rootChartIndex : (Dt.rootCharts ix.rootDim).index := ix.2.2.1
abbrev frameEquiv : Fin k ≃ (Fin ((Dt.rootCharts ix.rootDim).numFrameVectors ix.rootChartIndex) ⊕ Σ v : Fin ix.combinatorics.numVertices, Fin (ix.combinatorics.vertexKind v).numSections) := ix.2.2.2
abbrev rootParamDim : ℕ := 1 + N + ix.rootDim - q
abbrev paramDim : ℕ := Fintype.card (ix.combinatorics.ParameterCoordinate ix.rootParamDim)
def paramCoordEquiv : ix.combinatorics.ParameterCoordinate ix.rootParamDim ≃ Fin ix.paramDim := Fintype.equivFin _
def rootParamProj : StandardInnerSpace ix.paramDim →L[ℝ] StandardInnerSpace ix.rootParamDim := coordSelection fun j => ix.paramCoordEquiv (.inl j)
def vertexParamProj (v : Fin ix.combinatorics.numVertices) : StandardInnerSpace ix.paramDim →L[ℝ] StandardInnerSpace (ix.combinatorics.vertexKind v).dim := coordSelection fun j => ix.paramCoordEquiv (.inr (.inl ⟨v, j⟩))
def attachingPoint (x : StandardInnerSpace ix.paramDim) (v : Fin ix.combinatorics.numVertices) : RealFourSpace :=
  if h : ix.combinatorics.attachingKind v = 0 then coordSelection (fun m => ix.paramCoordEquiv (.inr (.inr ⟨⟨v, h⟩, m⟩))) x
  else if ix.combinatorics.attachingKind v = 1 then 0 else EuclideanSpace.single 0 1
def rootFrame (x : StandardInnerSpace ix.paramDim) (e : Fin k) : ThickenedTargetSpace 𝒜 V N :=
  match ix.frameEquiv e with
  | .inl j => (Dt.rootCharts ix.rootDim).frameVectors ix.rootChartIndex (ix.rootParamProj x) j
  | .inr _ => 0
def vertexFrame (x : StandardInnerSpace ix.paramDim) (e : Fin k) (v : Fin ix.combinatorics.numVertices) : RealFourSpace → V :=
  match ix.frameEquiv e with
  | .inl _ => 0
  | .inr ⟨v', j⟩ => if v' = v then (ix.combinatorics.vertexKind v').kernelBasis (ix.vertexParamProj v' x) j else 0
def tree (x : StandardInnerSpace ix.paramDim) : BubbleTree B N k :=
  ⟨(Dt.rootCharts ix.rootDim).bundle ix.rootChartIndex, (Dt.rootCharts ix.rootDim).configuration ix.rootChartIndex (ix.rootParamProj x), ix.combinatorics.numVertices, ix.combinatorics.parent,
    fun v => (𝒜.chart (ix.combinatorics.chart v)).symm (ix.attachingPoint x (ix.combinatorics.rootAncestor v)), ix.combinatorics.chart, fun _ => (1, 1), ix.attachingPoint x,
    fun v => (ix.combinatorics.vertexKind v).connection (ix.vertexParamProj v x), fun _ => 1, ix.rootFrame x, ix.vertexFrame x⟩
end CoverIndex

def admissibleParamSet [MeasurableSpace X] (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ) {Dt : TreeChartData B p.numWords p.extension.numConstraints} {k : ℕ}
    (ix : CoverIndex Dt k) : Set (StandardInnerSpace ix.paramDim) :=
  {x | ix.rootParamProj x ∈ (Dt.rootCharts ix.rootDim).domain ix.rootChartIndex ∧ (∀ v, ix.vertexParamProj v x ∈ (ix.combinatorics.vertexKind v).domain) ∧ BubbleTree.IsAdmissible (p := p) (ix.tree x) 𝒟 ε₀}

structure IsRegularCoverData [MeasurableSpace X] (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) (b ε : ℝ) (Dt : TreeChartData B p.numWords p.extension.numConstraints) : Prop where
  root_regular_of_mem : ∀ d i, (∀ ζ ∈ (Dt.rootCharts d).domain i, MemThickenedRegion 𝒟 p b ε ((Dt.rootCharts d).bundle i) ((Dt.rootCharts d).configuration i ζ) ∧
      p.IsOrthonormalSolutionBasis (((Dt.rootCharts d).bundle i).metric 𝒟.metric ((Dt.rootCharts d).configuration i ζ).time) ((Dt.rootCharts d).configuration i ζ).configuration ((Dt.rootCharts d).frameVectors i ζ)) ∧
    (∃ C, LipschitzOnWith C (fun ζ => (((Dt.rootCharts d).configuration i ζ).time, ((Dt.rootCharts d).configuration i ζ).spinorParameter, ((Dt.rootCharts d).configuration i ζ).curvatureParameter,
      fun j => ((Dt.rootCharts d).frameVectors i ζ j).2)) ((Dt.rootCharts d).domain i)) ∧
    ∀ a, IteratedFDerivTwoDistBoundedOnCompacts ((Dt.rootCharts d).domain i) (𝒜.chartTarget a) (fun ζ => ((Dt.rootCharts d).configuration i ζ).configuration.potential a) ∧
      IteratedFDerivTwoDistBoundedOnCompacts ((Dt.rootCharts d).domain i) (𝒜.chartTarget a) (fun ζ => ((Dt.rootCharts d).configuration i ζ).configuration.matterField a) ∧
      ∀ j, IteratedFDerivTwoDistBoundedOnCompacts ((Dt.rootCharts d).domain i) (𝒜.chartTarget a) fun ζ => ((Dt.rootCharts d).frameVectors i ζ j).1 a
  root_covers : ∀ d (B' : B.EquivalentOffFinite) (y : StabilizedConfiguration 𝒜 r s V p.numWords), MemThickenedRegion 𝒟 p b ε B' y → y.time ∈ Icc (0 : ℝ) 1 →
    p.finrankSpan (B'.metric 𝒟.metric y.time) y.configuration = d → p.extension.numConstraints ≤ p.numWords + d ∧ ∃ i, ∃ ζ ∈ (Dt.rootCharts d).domain i, ∃ h,
      IsBundleIsomorphism B'.1 ((Dt.rootCharts d).bundle i).1 h ∧ ((Dt.rootCharts d).configuration i ζ).EqOnTargets (y.gaugeTransform (B'.metric 𝒟.metric) h)
  vertex_admissible_of_mem : ∀ j e i, (∀ x ∈ (Dt.bubbleCharts j e).domain i, ((Dt.bubbleCharts j e).connection i x).IsSmoothAntiSelfDual ∧ ((Dt.bubbleCharts j e).connection i x).clutchingMap = (Dt.bubbleCharts j e).gauge i ∧
      ((Dt.bubbleCharts j e).connection i x).IsOrthonormalKernelBasis P ((Dt.bubbleCharts j e).sections i x)) ∧
    IteratedFDerivTwoDistBoundedOnCompacts ((Dt.bubbleCharts j e).domain i) univ (fun x => ((Dt.bubbleCharts j e).connection i x).potential) ∧
    IteratedFDerivTwoDistBoundedOnCompacts ((Dt.bubbleCharts j e).domain i) univ (fun x => ((Dt.bubbleCharts j e).connection i x).potentialAtInfinity) ∧
    (∀ m, IteratedFDerivTwoDistBoundedOnCompacts ((Dt.bubbleCharts j e).domain i) univ fun x => (Dt.bubbleCharts j e).sections i x m) ∧
    ∃ C, LipschitzOnWith C (fun x => ((Dt.bubbleCharts j e).connection i x).energy) ((Dt.bubbleCharts j e).domain i)
  vertex_covers : ∀ j (v : TwoChartConnection r s), v.IsSmoothAntiSelfDual → 0 < v.energy → v.IsCentred →
    (v.codiffSelfDualKernelDim = j + 5 → ∃ i, ∃ x ∈ (Dt.bubbleCharts j false).domain i, ∃ h0 h1, v.BasedIsomorphism ((Dt.bubbleCharts j false).connection i x) h0 h1) ∧
    (v.codiffSelfDualKernelDim = j + 6 → (∃ (ρ q : ℚ) (a : Fin 3) (α : GaugeAlgebraBasisIndex r s), 0 < ρ ∧ v.HasAxisFieldComponent ρ q a α ∧ v.IsRotationRegularAt ρ a α) →
      ∃ i, ∃ x ∈ (Dt.bubbleCharts j true).domain i, ∃ h0 h1, v.BasedIsomorphism ((Dt.bubbleCharts j true).connection i x) h0 h1)

end BubbleTreeCover
end MonopoleEquations
