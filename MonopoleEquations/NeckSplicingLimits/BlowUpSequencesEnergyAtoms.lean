import MonopoleEquations.NeckSplicingLimits.LocalControlHypotheses
import MonopoleEquations.NeckSplicingLimits.AffinePullbackNeckGauges
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}

def frameLeftRightMulConj (e : Frame) (z : RealFourSpace) (pq : ℍ × ℍ) : RealFourSpace →L[ℝ] RealFourSpace := e z ∘L leftRightMulCLM (star pq.1) (star pq.2)

structure ControlledFamilyOnBall (l : Filter ι) (C : ℕ → ℝ → ℝ) (K : ℕ → ℝ) (e : ι → Frame) (A : ι → GaugePotential r s)
    (j : ι → ℕ → RealFourSpace → ℝ) (x₀ : RealFourSpace) (R₀ : ℝ) (e' : Frame) : Prop where
  radius_pos_and_le_one : 0 < R₀ ∧ R₀ ≤ 1
  smoothOn_limitFrame : e'.IsSmoothOn (ball x₀ R₀)
  tendstoSmoothLocally_frames : TendstoSmoothLocally l (ball x₀ R₀) e e'
  eventually_controlled : ∀ᶠ n in l, JetDensityControl C K (e n) (A n) (ball x₀ R₀) (j n)

structure IsBlowUpSequenceAt (l : Filter ι) (z : ι → RealFourSpace) (lam : ι → ℝ) (pq : ℍ × ℍ) (x₀ : RealFourSpace) : Prop where
  scale_pos : ∀ n, 0 < lam n
  tendsto_scale_zero : Tendsto lam l (𝓝 0)
  tendsto_center : Tendsto z l (𝓝 x₀)
  norm_rotation_eq_one : ‖pq.1‖ = 1 ∧ ‖pq.2‖ = 1

structure TendstoRescaledPotentialAwayFrom (l : Filter ι) (e : ι → Frame) (A : ι → GaugePotential r s) (z : ι → RealFourSpace) (lam : ι → ℝ) (pq : ℍ × ℍ)
    (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (K : Set RealFourSpace) (A' : GaugePotential r s) : Prop where
  eventuallyUnitaryLocally_gauge : EventuallyUnitaryLocally l g Kᶜ
  tendstoSmoothLocally_gaugeTransform : TendstoSmoothLocally l Kᶜ (fun n => gaugeTransform (rescaledFrame (e n) (z n) (lam n) pq) (g n) (rescaledPotential (e n) (A n) (z n) (lam n) pq)) A'

def RescaledWeightedBoundedAwayFrom (l : Filter ι) (e : ι → Frame) (j : ι → ℕ → RealFourSpace → ℝ) (z : ι → RealFourSpace) (lam : ι → ℝ) (pq : ℍ × ℍ)
    (K : Set RealFourSpace) : Prop := ∀ y ∉ K, ∃ ρ > 0, ∀ k, ∃ M, ∀ᶠ n in l, ∀ y' ∈ ball y ρ,
  lam n ^ (2 * k + 4) * j n k (rescalingMap (e n) (z n) (lam n) pq y') ≤ M

def blowUpConfiguration (e : Frame) (A : GaugePotential r s) (U : Set RealFourSpace) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) : LocalConfiguration r s V :=
  ⟨rescalingMap e z lam pq ⁻¹' U, rescaledFrame e z lam pq, rescaledPotential e A z lam pq, 0⟩

def antiSelfDualEnergyCoordDensity (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : ℝ := antiSelfDualEnergyDensity e A x * e.volumeDensity x

structure EnergyAtom (ι : Type) where
  center : ι → RealFourSpace
  scale : ι → ℝ
  charge : ℕ
structure BubbleNode (ι : Type) (r s : ℕ) where
  center : ι → RealFourSpace
  scale : ι → ℝ
  rotation : ℍ × ℍ
  gauge : ι → RealFourSpace → GaugeAmbientAlgebra r s
  limitConnection : TwoChartConnection r s
  bubblePoints : Finset RealFourSpace
  charge : RealFourSpace → ℕ
structure IsConcentratingEnergyAtomAt (l : Filter ι) (e : ι → Frame) (A : ι → GaugePotential r s) (x₀ : RealFourSpace) (a : EnergyAtom ι) : Prop where
  tendsto_center : Tendsto a.center l (𝓝 x₀)
  eventually_scale_mem_Ioc : ∀ᶠ n in l, 0 < a.scale n ∧ a.scale n ≤ 1
  charge_pos : 0 < a.charge
  massConcentratesAt : MassConcentratesAt l (fun n => antiSelfDualEnergyCoordDensity (e n) (A n)) a.center a.scale (8 * Real.pi ^ 2 * a.charge)
def BubbleNode.childAtom (e : ι → Frame) (v : BubbleNode ι r s) (w : RealFourSpace) : EnergyAtom ι :=
  ⟨fun n => rescalingMap (e n) (v.center n) (v.scale n) v.rotation w, v.scale, v.charge w⟩

structure ResolvesAtom (l : Filter ι) (e : ι → Frame) (A : ι → GaugePotential r s) (j : ι → ℕ → RealFourSpace → ℝ) (x₀ : RealFourSpace) (a : EnergyAtom ι)
    (v : BubbleNode ι r s) : Prop where
  isBlowUpSequenceAt : IsBlowUpSequenceAt l v.center v.scale v.rotation x₀
  tendsto_scale_div_atomScale : Tendsto (fun n => v.scale n / a.scale n) l (𝓝 0)
  tendsto_dist_center_div_atomScale : Tendsto (fun n => ‖v.center n - a.center n‖ / a.scale n) l (𝓝 0)
  limit_isSmoothAntiSelfDual : v.limitConnection.IsSmoothAntiSelfDual
  tendstoRescaledPotential : TendstoRescaledPotentialAwayFrom l e A v.center v.scale v.rotation v.gauge ↑v.bubblePoints v.limitConnection.potential
  rescaledWeightedBounded : RescaledWeightedBoundedAwayFrom l e j v.center v.scale v.rotation ↑v.bubblePoints
  neckPointwiseDecay : NeckPointwiseDecay l (fun n x => √(j n 0 x)) v.center v.scale a.scale
  tendstoDensityAddAtoms : TendstoDensityAddAtoms l (fun n y => v.scale n ^ 4 * antiSelfDualEnergyDensity (e n) (A n) (rescalingMap (e n) (v.center n) (v.scale n) v.rotation y)) v.limitConnection.energyDensity v.bubblePoints
    fun w => 8 * Real.pi ^ 2 * v.charge w
  charge_pos_and_lt : ∀ w ∈ v.bubblePoints, 0 < v.charge w ∧ v.charge w < a.charge
  exists_energy_eq_nat_mul : ∃ μ : ℕ, v.limitConnection.energy = 8 * Real.pi ^ 2 * μ
  exists_ne_mem_of_energy_eq_zero : v.limitConnection.energy = 0 → ∃ w ∈ v.bubblePoints, ∃ w' ∈ v.bubblePoints, w ≠ w'

def HoleFillingUnderJetControl : Prop := ∀ (r s : ℕ) (C : ℕ → ℝ → ℝ) (K : ℕ → ℝ), ∃ β C₁ : ℝ, 0 < β ∧ ∀ (e : Frame) (A : GaugePotential r s)
  (U : Set RealFourSpace) (j : ℕ → RealFourSpace → ℝ) (z : RealFourSpace) (a b : ℝ), JetDensityControl C K e A U j → 0 < a → b ≤ β → ball z b ⊆ U →
  (∫ y in annulus z a b, j 0 y) ≤ β → HoleFillingInequality (j 0) z a b C₁ 1

def NeckDecayUnderJetControl : Prop := ∀ (r s : ℕ) (C : ℕ → ℝ → ℝ) (K : ℕ → ℝ), ∃ ε θ C' : ℝ, 0 < ε ∧ 0 < θ ∧
  0 < C' ∧ ∀ (e : Frame) (A : GaugePotential r s) (U : Set RealFourSpace) (j : ℕ → RealFourSpace → ℝ) (z : RealFourSpace) (a b : ℝ), JetDensityControl C K e A U j →
  0 < a → b ≤ ε → ball z (2 * b) ⊆ U → (∫ y in annulus z a b, antiSelfDualEnergyDensity e A y) ≤ ε →
  ∀ y, 2 * a ≤ ‖y - z‖ → ‖y - z‖ ≤ b / 2 → j 0 y ≤ C' * neckWeight θ a b ‖y - z‖ / ‖y - z‖ ^ 4

def RescalingNaturality : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (e : Frame) (U O : Set RealFourSpace) (A : GaugePotential r s) (z : RealFourSpace) (lam : ℝ)
  (pq : ℍ × ℍ) (g : RealFourSpace → GaugeAmbientAlgebra r s), e.IsSmoothOn U → ContDiffOn ℝ ∞ A U → (e z).IsInvertible → 0 < lam →
  ‖pq.1‖ = 1 → ‖pq.2‖ = 1 → IsOpen O → MapsTo (rescalingMap e z lam pq) O U → IsSmoothUnitaryOn g O →
  let e' := rescaledFrame e z lam pq
  let A' := gaugeTransform e' g (rescaledPotential e A z lam pq)
  let k : RealFourSpace → SpinGaugeMonoid r s := fun y => (pq.1, pq.2, g y)
  let ψ := rescalingMap e z lam pq
  e'.IsSmoothOn O ∧ ContDiffOn ℝ ∞ A' O ∧ (frameLeftRightMulConj e z pq).IsInvertible ∧ |(frameLeftRightMulConj e z pq).det| * e.volumeDensity z = 1 ∧
  ∀ y ∈ O, k y ∈ unitary (SpinGaugeMonoid r s) ∧ e'.volumeDensity y = |(frameLeftRightMulConj e z pq).det| * e.volumeDensity (ψ y) ∧
    ‖fieldStrength e' A' y‖ = lam ^ 2 * ‖fieldStrength e A (ψ y)‖ ∧ ‖antiSelfDualFieldStrength e' A' y‖ = lam ^ 2 * ‖antiSelfDualFieldStrength e A (ψ y)‖ ∧
    coordinatePotential e' A' y = gaugeTransform Frame.flat g (affinePullback (coordinatePotential e A) z lam (frameLeftRightMulConj e z pq)) y ∧
    (∀ χ : RealFourSpace → DeformationTargetFiber r s V, ContDiffOn ℝ ∞ χ U →
      P.adjointChiralCodiffOperator e' A' (fun x => P.targetFiberAction (k x) (χ (ψ x))) y = lam • P.domainFiberAction (k y) (P.adjointChiralCodiffOperator e A χ (ψ y))) ∧
    (∀ χ : RealFourSpace → V, ContDiffOn ℝ ∞ χ U →
      P.chiralOperatorAdjoint e' A' (fun x => P.groupAction (g x) (P.quaternionMul pq.2 (χ (ψ x)))) y = lam • P.positiveAction (k y) (P.chiralOperatorAdjoint e A χ (ψ y))) ∧
    ∀ u : RealFourSpace → DeformationDomainFiber r s V, ContDiffOn ℝ ∞ u U → ∀ m,
      iteratedCovariantDerivNormSq e' (P.domainFiberConnection e' A') m (fun x => P.domainFiberAction (k x) (u (ψ x))) y =
        lam ^ (2 * m) * iteratedCovariantDerivNormSq e (P.domainFiberConnection e A) m u (ψ y)

def CoordinatePotentialComparison : Prop := (∀ (r s : ℕ) (K : ℝ), ∃ C : ℝ, 0 < C ∧ ∀ (e : Frame) (U : Set RealFourSpace) (A : GaugePotential r s),
    e.IsSmoothOn U → FrameBoundedOn e U 0 K → ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ (coordinatePotential e A) U ∧ ∀ x ∈ U,
    ‖fieldStrength Frame.flat (coordinatePotential e A) x‖ ≤ C * ‖fieldStrength e A x‖ ∧ ‖antiSelfDualFieldStrength e A x‖ ≤ ‖fieldStrength e A x‖ ∧
    C⁻¹ ≤ e.volumeDensity x ∧ e.volumeDensity x ≤ C ∧ ∀ g : RealFourSpace → GaugeAmbientAlgebra r s,
      coordinatePotential e (gaugeTransform e g A) x = gaugeTransform Frame.flat g (coordinatePotential e A) x) ∧
  ForallRepresentation fun r s _ _ _ _ _ => ∀ (ι : Type) (l : Ultrafilter ι) (U : Set RealFourSpace) (e : ι → Frame) (e' : Frame)
    (A : ι → GaugePotential r s) (z : ι → RealFourSpace) (lam : ι → ℝ) (pq : ℍ × ℍ) (x₀ : RealFourSpace), e'.IsSmoothOn U → x₀ ∈ U →
    TendstoSmoothLocally (l : Filter ι) U e e' → (∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (A n) U) →
    IsBlowUpSequenceAt (l : Filter ι) z lam pq x₀ →
    ShrinkingAffineChart (l : Filter ι) z lam (fun n => frameLeftRightMulConj (e n) (z n) pq) x₀ (frameLeftRightMulConj e' x₀ pq) ∧
    |(frameLeftRightMulConj e' x₀ pq).det| * e'.volumeDensity x₀ = 1 ∧
    TendstoSmoothLocally (l : Filter ι) univ (fun n => rescaledFrame (e n) (z n) (lam n) pq) Frame.flat ∧
    (∀ ρ > 0, ∀ R : ℝ, ∀ᶠ n in (l : Filter ι), (e n (z n)).IsInvertible ∧
      MapsTo (rescalingMap (e n) (z n) (lam n) pq) (ball 0 R) (ball x₀ ρ)) ∧
    ∀ g K A', TendstoRescaledPotentialAwayFrom (l : Filter ι) e A z lam pq g K A' ↔
      TendstoGaugedAffinePullback (l : Filter ι) (fun n => coordinatePotential (e n) (A n)) z lam (fun n => frameLeftRightMulConj (e n) (z n) pq) g Kᶜ A'

def RescaledFamilyBounds : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (ι : Type) (l : Ultrafilter ι) (C : ℕ → ℝ → ℝ)
  (K : ℕ → ℝ) (e : ι → Frame) (A : ι → GaugePotential r s) (j : ι → ℕ → RealFourSpace → ℝ) (x₀ : RealFourSpace) (R₀ : ℝ) (e' : Frame),
  ControlledFamilyOnBall (l : Filter ι) C K e A j x₀ R₀ e' → ∀ z lam pq, IsBlowUpSequenceAt (l : Filter ι) z lam pq x₀ →
  let D : ι → LocalConfiguration r s V := fun n => blowUpConfiguration (e n) (A n) (ball x₀ R₀) (z n) (lam n) pq
  let j' : ι → ℕ → RealFourSpace → ℝ := fun n k y => lam n ^ (2 * k + 4) * j n k (rescalingMap (e n) (z n) (lam n) pq y)
  EventuallySmoothLocally l D univ ∧ JetDensityFamily C l (fun n => (D n).frame) j' univ Frame.flat ∧
  ∃ E : ℝ, ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in (l : Filter ι), IntegrableOn (j' n 0) (ball 0 R) ∧
    (∫ y in ball (0 : RealFourSpace) R, j' n 0 y) ≤ E ∧ (∫ y in ball (0 : RealFourSpace) R, (j' n 0 y - (D n).fieldStrengthNormSq y)) ≤ ε ∧
    ContinuousOn (D n).fieldStrengthNormSq (ball 0 R) ∧ FrameBoundedOn (D n).frame (ball 0 R) 2 2 ∧ ∀ y ∈ ball (0 : RealFourSpace) R,
      ‖selfDualFieldStrength (D n).frame (D n).potential y‖ ≤ ε ∧ (∀ k, (D n).jetNormSq P k y ≤ j' n k y) ∧ (D n).fieldStrengthNormSq y ≤ j' n 0 y ∧
      antiSelfDualEnergyDensity (D n).frame (D n).potential y = lam n ^ 4 * antiSelfDualEnergyDensity (e n) (A n) (rescalingMap (e n) (z n) (lam n) pq y)

def AntiSelfDualPunctureBound : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (ι : Type) (l : Ultrafilter ι) (D : ι → LocalConfiguration r s V)
  (w : RealFourSpace) (R δ K : ℝ), 0 < R → 0 < δ → (∀ n, (D n).spinor = 0) → EventuallySmoothLocally l D (ball w R \ {w}) →
  TendstoSmoothLocally (l : Filter ι) (ball w R \ {w}) (fun n => (D n).frame) Frame.flat → EventuallyJetBoundedLocally P l D (ball w R \ {w}) →
  (∀ y ∈ ball w R \ {w}, Tendsto (fun n => ‖selfDualFieldStrength (D n).frame (D n).potential y‖) l (𝓝 0) ∧
    ∀ᶠ n in (l : Filter ι), (D n).fieldStrengthNormSq y ≤ K * ‖y - w‖ ^ (δ - 4)) → EventuallyJetBoundedPunctured P l D {w}

def RescaledBubbleLimitAtPoint : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (ι : Type) (l : Ultrafilter ι) (C : ℕ → ℝ → ℝ)
  (K : ℕ → ℝ) (e : ι → Frame) (A : ι → GaugePotential r s) (j : ι → ℕ → RealFourSpace → ℝ) (x₀ : RealFourSpace) (R₀ : ℝ) (e' : Frame),
  ControlledFamilyOnBall (l : Filter ι) C K e A j x₀ R₀ e' → ∀ z lam pq, IsBlowUpSequenceAt (l : Filter ι) z lam pq x₀ →
  ∃ (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (v : TwoChartConnection r s) (S : Finset RealFourSpace) (N : RealFourSpace → ℕ) (μ : ℕ), v.IsSmoothAntiSelfDual ∧
    TendstoRescaledPotentialAwayFrom (l : Filter ι) e A z lam pq g ↑S v.potential ∧ RescaledWeightedBoundedAwayFrom (l : Filter ι) e j z lam pq ↑S ∧
    v.energy = 8 * Real.pi ^ 2 * μ ∧ (∀ w ∈ S, 0 < N w) ∧
    TendstoDensityAddAtoms (l : Filter ι) (fun n y => lam n ^ 4 * antiSelfDualEnergyDensity (e n) (A n) (rescalingMap (e n) (z n) (lam n) pq y)) v.energyDensity S
      fun w => 8 * Real.pi ^ 2 * N w

def ExistsResolvingNode : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (ι : Type) (l : Ultrafilter ι) (C : ℕ → ℝ → ℝ)
  (K : ℕ → ℝ) (e : ι → Frame) (A : ι → GaugePotential r s) (j : ι → ℕ → RealFourSpace → ℝ) (x₀ : RealFourSpace) (R₀ : ℝ) (e' : Frame),
  ControlledFamilyOnBall (l : Filter ι) C K e A j x₀ R₀ e' → ∀ a, IsConcentratingEnergyAtomAt (l : Filter ι) e A x₀ a →
  ∃ v, ResolvesAtom (l : Filter ι) e A j x₀ a v ∧ v.rotation = (1, 1)

def ResolvingNodeAffineInvariance : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (ι : Type) (l : Ultrafilter ι) (C : ℕ → ℝ → ℝ)
  (K : ℕ → ℝ) (e : ι → Frame) (A : ι → GaugePotential r s) (j : ι → ℕ → RealFourSpace → ℝ) (x₀ : RealFourSpace) (R₀ : ℝ) (e' : Frame),
  ControlledFamilyOnBall (l : Filter ι) C K e A j x₀ R₀ e' → ∀ a v, IsConcentratingEnergyAtomAt (l : Filter ι) e A x₀ a →
  ResolvesAtom (l : Filter ι) e A j x₀ a v →
  v.rotation = (1, 1) → ∀ (c : RealFourSpace) (κ : ℝ) (h : ℍ), 0 < κ → ‖h‖ = 1 →
  ∃ v', ResolvesAtom (l : Filter ι) e A j x₀ a v' ∧ v'.rotation = (star h, 1) ∧
    (∀ y, v'.limitConnection.energyDensity y = κ ^ 4 * v.limitConnection.energyDensity (c + κ • leftRightMulCLM h 1 y)) ∧ ∀ y, y ∈ v'.bubblePoints ↔ c + κ • leftRightMulCLM h 1 y ∈ v.bubblePoints

def ExistsNormalFormResolvingNode : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (ι : Type) (l : Ultrafilter ι) (C : ℕ → ℝ → ℝ)
  (K : ℕ → ℝ) (e : ι → Frame) (A : ι → GaugePotential r s) (j : ι → ℕ → RealFourSpace → ℝ) (x₀ : RealFourSpace) (R₀ : ℝ) (e' : Frame),
  ControlledFamilyOnBall (l : Filter ι) C K e A j x₀ R₀ e' → ∀ a, IsConcentratingEnergyAtomAt (l : Filter ι) e A x₀ a →
  ∃ v, ResolvesAtom (l : Filter ι) e A j x₀ a v ∧ v.rotation.2 = 1 ∧ (0 < v.limitConnection.energy → v.limitConnection.IsCentred) ∧
    (v.limitConnection.energy = 0 → 0 ∈ v.bubblePoints ∧ EuclideanSpace.single 0 1 ∈ v.bubblePoints) ∧
    ∀ w ∈ v.bubblePoints, IsConcentratingEnergyAtomAt (l : Filter ι) e A x₀ (v.childAtom e w)

def AdjointSolutionNeckDecay : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (ι : Type) (l : Ultrafilter ι) (C : ℕ → ℝ → ℝ)
  (K : ℕ → ℝ) (e : ι → Frame) (A : ι → GaugePotential r s) (j : ι → ℕ → RealFourSpace → ℝ) (x₀ : RealFourSpace) (R₀ : ℝ) (e' : Frame),
  ControlledFamilyOnBall (l : Filter ι) C K e A j x₀ R₀ e' →
  ∀ (z : ι → RealFourSpace) (lam ρ : ι → ℝ) (χ h : ι → RealFourSpace → V) (K' : ℝ), Tendsto z l (𝓝 x₀) →
  (∀ᶠ n in (l : Filter ι), 0 < lam n ∧ 0 < ρ n ∧ ρ n ≤ 1 ∧ ContDiffOn ℝ ∞ (χ n) (ball x₀ R₀) ∧
    ContDiffOn ℝ ∞ (h n) (ball x₀ R₀) ∧ ∀ x ∈ ball x₀ R₀, P.chiralOperatorAdjoint (e n) (A n) (χ n) x = h n x ∧ ‖h n x‖ ≤ K' ∧
      iteratedCovariantDerivNormSq (e n) (P.positiveSpinorConnection (e n) (A n)) 1 (h n) x ≤ K' * (1 + j n 0 x)) →
  NeckPointwiseDecay (l : Filter ι) (fun n x => √(j n 0 x)) z lam ρ →
  (∃ R₁, ∀ R ≥ R₁, ∃ M, ∀ᶠ n in (l : Filter ι), ∀ x, ‖x - z n‖ = R * lam n → ‖χ n x‖ ≤ M / lam n ^ 2) →
  (∃ δ₁ > 0, ∀ δ ∈ Ioc 0 δ₁, ∃ M, ∀ᶠ n in (l : Filter ι), ∀ x, ‖x - z n‖ = δ * ρ n →
    ‖χ n x‖ ≤ M / ρ n ^ 2) →
  NeckPointwiseDecay (l : Filter ι) (fun n x => ‖χ n x‖) z lam ρ

end MonopoleEquations
