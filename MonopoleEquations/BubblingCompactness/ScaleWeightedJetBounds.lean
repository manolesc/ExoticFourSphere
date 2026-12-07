import MonopoleEquations.ConnectionsAndCurvature.SelfDualTensorsAndGaugeFields
import MonopoleEquations.BubblingCompactness.EllipticRegularityStatements
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
noncomputable def iteratedCovariantDerivAlong (e : Frame) (Γ : Connection W) : List (Fin 4) → (RealFourSpace → W) → RealFourSpace → W
  | [], u => u
  | i :: I, u => covariantDerivAlong e Γ i (iteratedCovariantDerivAlong e Γ I u)
def sumCovariantDerivSq (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) : W := ∑ i, covariantDerivAlong e Γ i (covariantDerivAlong e Γ i u) x
def iteratedCovariantDerivNormSq (e : Frame) (Γ : Connection W) (k : ℕ) (u : RealFourSpace → W) (x : RealFourSpace) : ℝ :=
  ∑ I : Fin k → Fin 4, ‖iteratedCovariantDerivAlong e Γ (List.ofFn I) u x‖ ^ 2
def JetsBoundedByScale (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (w d : ℕ) (x : RealFourSpace) (t : ℝ) : Prop :=
  ∀ I : List (Fin 4), I.length + w ≤ d → ‖iteratedCovariantDerivAlong e Γ I u x‖ ≤ t ^ (I.length + w)
end

structure FramedScaleFamily (ι : Type) where
  domain : ι → Set RealFourSpace
  frame : ι → Frame
  jetBound : ι → ℕ → RealFourSpace → ℝ → Prop
  frame_isSmoothOn : ∀ n, (frame n).IsSmoothOn (domain n)
  jetBound_of_succ : ∀ n d x t, jetBound n (d + 1) x t → jetBound n d x t
  nonneg_of_jetBound : ∀ n d x t, jetBound n d x t → 0 ≤ t

structure FramedScaleFamily.HasWeight {ι W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (F : FramedScaleFamily ι)
    (Γ : ι → Connection W) (s : ι → RealFourSpace → W) (w d : ℕ) : Prop where
  contDiffOn_connection : ∀ n, ContDiffOn ℝ ∞ (Γ n) (F.domain n)
  contDiffOn_section : ∀ n, ContDiffOn ℝ ∞ (s n) (F.domain n)
  norm_iteratedCovariantDeriv_le : ∀ k, ∃ C : ℝ, ∀ n, ∀ x ∈ F.domain n, ∀ t, F.jetBound n (d + k) x t → ∀ I : List (Fin 4), I.length = k →
    ‖iteratedCovariantDerivAlong (F.frame n) (Γ n) I (s n) x‖ ≤ C * t ^ (w + k)

def HasWeightLinearityRules : Prop := ∀ (ι W W' : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (F : FramedScaleFamily ι) (Γ : ι → Connection W) (Γ' : ι → Connection W'),
  (∀ s s' w d, F.HasWeight Γ s w d → (∀ n, EqOn (s' n) (s n) (F.domain n)) → F.HasWeight Γ s' w d) ∧
  (∀ s w d d', F.HasWeight Γ s w d → d ≤ d' → F.HasWeight Γ s w d') ∧
  (∀ s s' w d, F.HasWeight Γ s w d → F.HasWeight Γ s' w d → F.HasWeight Γ (fun n x => s n x + s' n x) w d) ∧
  (∀ (κ : Type) (S : Finset κ) (s : κ → ι → RealFourSpace → W) w d, (∀ n, ContDiffOn ℝ ∞ (Γ n) (F.domain n)) →
    (∀ a ∈ S, F.HasWeight Γ (s a) w d) → F.HasWeight Γ (fun n x => ∑ a ∈ S, s a n x) w d) ∧
  (∀ (L : W →L[ℝ] W') s w d, (∀ n, ContDiffOn ℝ ∞ (Γ' n) (F.domain n)) →
    (∀ n x i v, Γ' n x i (L v) = L (Γ n x i v)) → F.HasWeight Γ s w d →
    F.HasWeight Γ' (fun n x => L (s n x)) w d) ∧
  (∀ s w d i, F.HasWeight Γ s w d → F.HasWeight Γ (fun n => covariantDerivAlong (F.frame n) (Γ n) i (s n)) (w + 1) (d + 1))

def HasWeightBilinearRule : Prop := ∀ (ι W₁ W₂ W : Type) [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
  [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (F : FramedScaleFamily ι) (Γ₁ : ι → Connection W₁) (Γ₂ : ι → Connection W₂) (Γ : ι → Connection W) (B : W₁ →L[ℝ] W₂ →L[ℝ] W),
  (∀ n, ContDiffOn ℝ ∞ (Γ n) (F.domain n)) →
  (∀ n x i u v, Γ n x i (B u v) = B (Γ₁ n x i u) v + B u (Γ₂ n x i v)) →
  ∀ s₁ s₂ w₁ w₂ d, F.HasWeight Γ₁ s₁ w₁ d → F.HasWeight Γ₂ s₂ w₂ d →
    F.HasWeight Γ (fun n x => B (s₁ n x) (s₂ n x)) (w₁ + w₂) d

def CovariantDerivCommutatorIdentities : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
  (U : Set RealFourSpace) (Γ : Connection W) (u : RealFourSpace → W), e.IsSmoothOn U → ContDiffOn ℝ ∞ Γ U → ContDiffOn ℝ ∞ u U →
  (∀ I, ContDiffOn ℝ ∞ (iteratedCovariantDerivAlong e Γ I u) U) ∧
  (∀ x ∈ U, ∀ i j, covariantDerivAlong e Γ i (covariantDerivAlong e Γ j u) x - covariantDerivAlong e Γ j (covariantDerivAlong e Γ i u) x =
    curvature e Γ x i j (u x) + ∑ k, e.structureCoeff i j k x • covariantDerivAlong e Γ k u x) ∧
  (Γ.IsMetricOn U → ∀ x ∈ U, (∀ i, e.directionalDeriv i (fun y => ‖u y‖ ^ 2) x = 2 * ⟪u x, covariantDerivAlong e Γ i u x⟫) ∧
    frameSumSecondDeriv e (fun y => ‖u y‖ ^ 2) x = 2 * ∑ i, ‖covariantDerivAlong e Γ i u x‖ ^ 2 + 2 * ⟪u x, sumCovariantDerivSq e Γ u x⟫)

def HasWeightTraceSecondDerivRule : Prop := ∀ (ι R W : Type) [NormedAddCommGroup R] [InnerProductSpace ℝ R]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] (F : FramedScaleFamily ι) (ΓR : ι → Connection R) (Γ : ι → Connection W)
  (B : R →L[ℝ] W →L[ℝ] W) (f : Fin 4 → Fin 4 → ι → RealFourSpace → R),
  (∀ n x i u v, Γ n x i (B u v) = B (ΓR n x i u) v + B u (Γ n x i v)) →
  (∀ n, ∀ x ∈ F.domain n, ∀ i j, curvature (F.frame n) (Γ n) x i j = B (f i j n x)) →
  (∀ i j, F.HasWeight ΓR (f i j) 2 2) →
  (∀ i j k, F.HasWeight (fun _ => (0 : Connection ℝ)) (fun n => (F.frame n).structureCoeff i j k) 1 1) →
  ∀ s w, 1 ≤ w → F.HasWeight Γ s w w → F.HasWeight Γ (fun n => sumCovariantDerivSq (F.frame n) (Γ n) (s n)) (w + 2) (w + 1) →
  ∀ I : List (Fin 4), F.HasWeight Γ (fun n => sumCovariantDerivSq (F.frame n) (Γ n) (iteratedCovariantDerivAlong (F.frame n) (Γ n) I (s n)))
    (w + I.length + 2) (w + I.length + 1)

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure QuaternionicRepresentation.BracketIdentities (P : QuaternionicRepresentation r s V) : Prop where
  infinitesimalAction_bracket : ∀ ξ η, P.infinitesimalAction (InfinitesimalGaugeAlgebra.bracket ξ η) = P.infinitesimalAction ξ * P.infinitesimalAction η - P.infinitesimalAction η * P.infinitesimalAction ξ
  inner_infinitesimalAction_eq_neg : ∀ ξ v w, ⟪P.infinitesimalAction ξ v, w⟫ = -⟪v, P.infinitesimalAction ξ w⟫
  infinitesimalAction_commute_quaternionMul : ∀ ξ a, P.infinitesimalAction ξ * P.quaternionMul a = P.quaternionMul a * P.infinitesimalAction ξ
  bracket_scaledMomentMap : ∀ (τ : GaugeFactor r s → ℝ) ξ v w a, InfinitesimalGaugeAlgebra.bracket ξ (P.scaledMomentMap τ v w a) =
    P.scaledMomentMap τ (P.infinitesimalAction ξ v) w a + P.scaledMomentMap τ v (P.infinitesimalAction ξ w) a
  inner_bracket_eq_neg_inner_bracket : ∀ ξ η ζ : InfinitesimalGaugeAlgebra r s, ⟪InfinitesimalGaugeAlgebra.bracket ξ η, ζ⟫ = -⟪η, InfinitesimalGaugeAlgebra.bracket ξ ζ⟫
  bracket_anticomm : ∀ ξ η : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.bracket ξ η = -InfinitesimalGaugeAlgebra.bracket η ξ
  bracket_bracket : ∀ ξ η : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.bracket (InfinitesimalGaugeAlgebra.bracket ξ η) = InfinitesimalGaugeAlgebra.bracket ξ * InfinitesimalGaugeAlgebra.bracket η - InfinitesimalGaugeAlgebra.bracket η * InfinitesimalGaugeAlgebra.bracket ξ
def RepresentationBracketIdentities : Prop := ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (P : QuaternionicRepresentation r s V), P.IsQuaternionicUnitary → P.BracketIdentities

structure LocalConfiguration (r s : ℕ) (V : Type) where
  domain : Set RealFourSpace
  frame : Frame
  potential : GaugePotential r s
  spinor : RealFourSpace → V

namespace LocalConfiguration
variable (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (D : LocalConfiguration r s V)
structure IsSmooth : Prop where
  frame_isSmoothOn : D.frame.IsSmoothOn D.domain
  potential_contDiffOn : ContDiffOn ℝ ∞ D.potential D.domain
  spinor_contDiffOn : ContDiffOn ℝ ∞ D.spinor D.domain
def fieldStrengthComponent (i j : Fin 4) (x : RealFourSpace) : InfinitesimalGaugeAlgebra r s := fieldStrength D.frame D.potential x i j
def curvatureResidual (a : Fin 3) (x : RealFourSpace) : InfinitesimalGaugeAlgebra r s := P.curvatureResidual τ D.frame D.potential D.spinor x a
def chiralSecondOrderResidual : RealFourSpace → V := P.chiralOperatorAdjoint D.frame D.potential (P.chiralOperator D.frame D.potential D.spinor)
structure BackgroundJetBound (d : ℕ) (x : RealFourSpace) (t : ℝ) : Prop where
  nonneg : 0 ≤ t
  structureCoeff_jetLe : ∀ i j k, JetsBoundedByScale D.frame (0 : Connection ℝ) (D.frame.structureCoeff i j k) 1 d x t
  curvatureResidual_jetLe : ∀ a, JetsBoundedByScale D.frame (adjointConnection D.potential) (D.curvatureResidual P τ a) 2 (d + 1) x t
  chiralSecondOrderResidual_jetLe : JetsBoundedByScale D.frame (P.gaugeConnection D.potential) (D.chiralSecondOrderResidual P) 3 (d + 1) x t
structure FieldJetBound (d : ℕ) (x : RealFourSpace) (t : ℝ) : Prop where
  fieldStrength_jetLe : ∀ i j, JetsBoundedByScale D.frame (adjointConnection D.potential) (D.fieldStrengthComponent i j) 2 d x t
  spinor_jetLe : JetsBoundedByScale D.frame (P.gaugeConnection D.potential) D.spinor 1 d x t
def jetNormSq (k : ℕ) (x : RealFourSpace) : ℝ :=
  ∑ i, ∑ j, iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j) x + iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) (k + 1) D.spinor x
def smoothFamily : FramedScaleFamily {D : LocalConfiguration r s V // D.IsSmooth} where
  domain := fun D => D.1.domain
  frame := fun D => D.1.frame
  jetBound := fun D d x t => D.1.BackgroundJetBound P τ d x t ∧ D.1.FieldJetBound P d x t
  frame_isSmoothOn := fun D => D.2.frame_isSmoothOn
  jetBound_of_succ := fun _ _ _ _ h => ⟨⟨h.1.nonneg, fun i j k I hI => h.1.structureCoeff_jetLe i j k I (by omega),
    fun a I hI => h.1.curvatureResidual_jetLe a I (by omega), fun I hI => h.1.chiralSecondOrderResidual_jetLe I (by omega)⟩,
    ⟨fun i j I hI => h.2.fieldStrength_jetLe i j I (by omega), fun I hI => h.2.spinor_jetLe I (by omega)⟩⟩
  nonneg_of_jetBound := fun _ _ _ _ h => h.1.nonneg
end LocalConfiguration

def BasicFieldWeights : Prop := ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ), P.IsQuaternionicUnitary →
  (∀ i j k, (LocalConfiguration.smoothFamily P τ).HasWeight (fun _ => (0 : Connection ℝ)) (fun D => D.1.frame.structureCoeff i j k) 1 1) ∧
  (∀ i j, (LocalConfiguration.smoothFamily P τ).HasWeight (fun D => adjointConnection D.1.potential) (fun D => D.1.fieldStrengthComponent i j) 2 2) ∧
  (LocalConfiguration.smoothFamily P τ).HasWeight (fun D => P.gaugeConnection D.1.potential) (fun D => D.1.spinor) 1 1 ∧
  (∀ a, (LocalConfiguration.smoothFamily P τ).HasWeight (fun D => adjointConnection D.1.potential) (fun D x => selfDualFieldStrength D.1.frame D.1.potential x a) 2 1) ∧
  (∀ D : LocalConfiguration r s V, D.IsSmooth → ∀ x ∈ D.domain, ∀ i j, curvature D.frame (P.gaugeConnection D.potential) x i j = P.infinitesimalAction (D.fieldStrengthComponent i j x) ∧
    curvature D.frame (adjointConnection D.potential) x i j = InfinitesimalGaugeAlgebra.bracket (D.fieldStrengthComponent i j x)) ∧
  (LocalConfiguration.smoothFamily P τ).HasWeight (fun D => P.gaugeConnection D.1.potential) (fun D => sumCovariantDerivSq D.1.frame (P.gaugeConnection D.1.potential) D.1.spinor) 3 2

def FieldStrengthCyclicIdentity : Prop := ∀ (r s : ℕ) (e : Frame) (U : Set RealFourSpace) (A : GaugePotential r s), e.IsSmoothOn U →
  ContDiffOn ℝ ∞ A U → ∀ x ∈ U, ∀ i j k,
  covariantDerivAlong e (adjointConnection A) i (fun y => fieldStrength e A y j k) x + covariantDerivAlong e (adjointConnection A) j (fun y => fieldStrength e A y k i) x +
    covariantDerivAlong e (adjointConnection A) k (fun y => fieldStrength e A y i j) x =
  ∑ m, (e.structureCoeff i j m x • fieldStrength e A x m k + e.structureCoeff j k m x • fieldStrength e A x m i + e.structureCoeff k i m x • fieldStrength e A x m j)

def SecondCovariantDerivFieldStrengthWeight : Prop := ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ), P.IsQuaternionicUnitary → ∀ i j,
  (LocalConfiguration.smoothFamily P τ).HasWeight (fun D => adjointConnection D.1.potential) (fun D => sumCovariantDerivSq D.1.frame (adjointConnection D.1.potential) (D.1.fieldStrengthComponent i j)) 4 3

def JetNormSqSecondDerivLowerBound : Prop := ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ), P.IsQuaternionicUnitary → ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
  ∀ D : LocalConfiguration r s V, D.IsSmooth → ContDiffOn ℝ ∞ (D.jetNormSq P k) D.domain ∧ ∀ x ∈ D.domain,
    frameGradientSq D.frame (D.jetNormSq P k) x ≤ 4 * D.jetNormSq P k x * D.jetNormSq P (k + 1) x ∧
    ∀ t, D.BackgroundJetBound P τ (k + 3) x t → D.FieldJetBound P (k + 2) x t →
      (2 - ε) * D.jetNormSq P (k + 1) x - C * t ^ (2 * k + 6) ≤ frameSumSecondDeriv D.frame (D.jetNormSq P k) x ∧
      ‖sumCovariantDerivSq D.frame (P.gaugeConnection D.potential) D.spinor x‖ ≤ C * t ^ 3

end MonopoleEquations
