import MonopoleEquations.BubblingCompactness.CoupledFieldSystem
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def associatedConnection (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) (A : GaugePotential r s) : Connection W := fun x i => ρ (A x i)
structure IsSkewAdjointRepresentation (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) : Prop where
  map_bracket : ∀ ξ η, ρ (InfinitesimalGaugeAlgebra.bracket ξ η) = ρ ξ * ρ η - ρ η * ρ ξ
  inner_apply_left_eq_neg : ∀ ξ v w, ⟪ρ ξ v, w⟫ = -⟪v, ρ ξ w⟫

def fieldSpinorJetNormSq (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) (e : Frame) (A : GaugePotential r s) (ψ : RealFourSpace → W) (k : ℕ) (x : RealFourSpace) : ℝ :=
  ∑ a, ∑ b, iteratedCovariantDerivNormSq e (adjointConnection A) k (fun y => fieldStrength e A y a b) x + iteratedCovariantDerivNormSq e (associatedConnection ρ A) (k + 1) ψ x

def fieldSpinorScaleFamily {ι : Type} (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) (U : ι → Set RealFourSpace) (e : ι → Frame) (A : ι → GaugePotential r s)
    (ψ : ι → RealFourSpace → W) (h : ∀ n, (e n).IsSmoothOn (U n)) : FramedScaleFamily ι where
  domain := U
  frame := e
  jetBound := fun n d x t => 1 ≤ t ∧ (∀ a b, JetsBoundedByScale (e n) (adjointConnection (A n)) (fun y => fieldStrength (e n) (A n) y a b) 2 d x t) ∧
    JetsBoundedByScale (e n) (associatedConnection ρ (A n)) (ψ n) 1 d x t
  frame_isSmoothOn := h
  jetBound_of_succ := fun _ _ _ _ h => ⟨h.1, fun a b I hI => h.2.1 a b I (by omega), fun I hI => h.2.2 I (by omega)⟩
  nonneg_of_jetBound := fun _ _ _ _ h => le_trans zero_le_one h.1

def HasWeightMonotoneAndBoundedSections : Prop := ∀ (ι W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (F : FramedScaleFamily ι)
  (Γ : ι → Connection W), (∀ n d x t, F.jetBound n d x t → 1 ≤ t) →
  (∀ u w w' d, F.HasWeight Γ u w d → w ≤ w' → F.HasWeight Γ u w' d) ∧
  (UniformlyBoundedFrames ⊤ F.domain F.frame → (∀ i j k, F.HasWeight (fun _ => (0 : Connection ℝ)) (fun n => (F.frame n).structureCoeff i j k) 0 0) ∧
    (∀ i j k, F.HasWeight (fun _ => (0 : Connection ℝ)) (fun n => (F.frame n).connectionCoeff i j k) 0 0) ∧
    ∀ u : ι → RealFourSpace → W, (∀ k, UniformContDiffBound ⊤ F.domain k u) → (∀ n, ContDiffOn ℝ ∞ (Γ n) (F.domain n)) →
      (∃ N : Submodule ℝ W, (∀ n x, u n x ∈ N) ∧ ∀ n x i, ∀ v ∈ N, Γ n x i v = 0) → F.HasWeight Γ u 0 0)

def ConnectionPerturbationJetBound : Prop := ∀ (ι W κ : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Fintype κ]
  (U : ι → Set RealFourSpace) (e : ι → Frame) (Γ Γ' : ι → Connection W) (a : ι → Fin 4 → κ → RealFourSpace → ℝ)
  (L : κ → W →L[ℝ] W), UniformlyBoundedFrames ⊤ U e → (∀ n, ContDiffOn ℝ ∞ (Γ n) (U n)) →
  (∀ i c k, UniformContDiffBound ⊤ U k fun n => a n i c) → (∀ n x i c v, Γ n x i (L c v) = L c (Γ n x i v)) →
  (∀ n, ∀ x ∈ U n, ∀ i, Γ' n x i = Γ n x i + ∑ c, a n i c x • L c) →
  ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ n (u : RealFourSpace → W), ContDiffOn ℝ ∞ u (U n) → ∀ x ∈ U n,
    iteratedCovariantDerivNormSq (e n) (Γ' n) k u x ≤ C * ∑ i ∈ Finset.range (k + 1), iteratedCovariantDerivNormSq (e n) (Γ n) i u x

def FieldSpinorJetDensityInequalities : Prop := ∀ (r s : ℕ) (ι W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) (U : ι → Set RealFourSpace) (e : ι → Frame) (A : ι → GaugePotential r s) (ψ : ι → RealFourSpace → W)
  (h : ∀ n, (e n).IsSmoothOn (U n)), IsSkewAdjointRepresentation ρ → UniformlyBoundedFrames ⊤ U e →
  (∀ n, ContDiffOn ℝ ∞ (A n) (U n) ∧ ContDiffOn ℝ ∞ (ψ n) (U n)) →
  ((∀ i j, (fieldSpinorScaleFamily ρ U e A ψ h).HasWeight (fun n => adjointConnection (A n)) (fun n x => fieldStrength (e n) (A n) x i j) 2 2) ∧
    (fieldSpinorScaleFamily ρ U e A ψ h).HasWeight (fun n => associatedConnection ρ (A n)) ψ 1 1 ∧
    ∀ n, ∀ x ∈ U n, ∀ i j, curvature (e n) (associatedConnection ρ (A n)) x i j = ρ (fieldStrength (e n) (A n) x i j)) ∧
  ((∀ a, (fieldSpinorScaleFamily ρ U e A ψ h).HasWeight (fun n => adjointConnection (A n)) (fun n x => selfDualFieldStrength (e n) (A n) x a) 2 1) →
    (fieldSpinorScaleFamily ρ U e A ψ h).HasWeight (fun n => associatedConnection ρ (A n)) (fun n => sumCovariantDerivSq (e n) (associatedConnection ρ (A n)) (ψ n)) 3 2 →
    ∃ C : ℕ → ℝ → ℝ, ∀ κ, 1 ≤ κ → ∃ κ', ∀ n (S : Set RealFourSpace), IsOpen S → S ⊆ U n →
      (∀ x ∈ S, ‖ψ n x‖ ≤ κ) → (∀ N, JetDensityInequalities C N (e n) S κ (fieldSpinorJetNormSq ρ (e n) (A n) (ψ n))) ∧
      ∀ x ∈ S, ‖sumCovariantDerivSq (e n) (associatedConnection ρ (A n)) (ψ n) x‖ ≤ κ' * (1 + √(fieldSpinorJetNormSq ρ (e n) (A n) (ψ n) 0 x) *
        √(√(fieldSpinorJetNormSq ρ (e n) (A n) (ψ n) 0 x))))

def SmallBallGradientEnergyBound : Prop := ∀ K κ E : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ (W : Type) [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W) (ψ : RealFourSpace → W) (f : RealFourSpace → ℝ) (z : RealFourSpace) (b : ℝ),
  0 < b → b ≤ 1 → e.IsSmoothOn (ball z (2 * b)) → FrameBoundedOn e (ball z (2 * b)) 2 K →
  Γ.IsMetricOn (ball z (2 * b)) → ContDiffOn ℝ ∞ ψ (ball z (2 * b)) → IntegrableOn f (ball z (2 * b)) →
  (∫ y in ball z (2 * b), f y) ≤ E →
  (∀ y ∈ ball z (2 * b), 0 ≤ f y ∧ ‖ψ y‖ ≤ κ ∧ ‖sumCovariantDerivSq e Γ ψ y‖ ≤
    κ * (1 + √(f y + iteratedCovariantDerivNormSq e Γ 1 ψ y) * √(√(f y + iteratedCovariantDerivNormSq e Γ 1 ψ y)))) →
  (∫ y in ball z b, iteratedCovariantDerivNormSq e Γ 1 ψ y) ≤ C * b

structure IsSmoothOrthogonalAction (act : GaugeAmbientAlgebra r s → W →L[ℝ] W) (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) : Prop where
  contDiff : ContDiff ℝ ∞ act
  map_one : act 1 = 1
  norm_apply_and_map_mul_of_mem_unitary : ∀ a ∈ unitary (GaugeAmbientAlgebra r s), (∀ w, ‖act a w‖ = ‖w‖) ∧ ∀ b, act (a * b) = act a * act b ∧
    act (b * a) = act b * act a
  fderiv_one_eq : ∀ ξ, fderiv ℝ act 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = ρ ξ

def FieldSpinorLocalCompactness : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (ι : Type) (l : Ultrafilter ι)
  (D : ι → LocalConfiguration r s V) (U : Set RealFourSpace) (e' : Frame) (W : Type) [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (act : GaugeAmbientAlgebra r s → W →L[ℝ] W)
  (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) (ψ : ι → RealFourSpace → W), IsSmoothOrthogonalAction act ρ → IsSkewAdjointRepresentation ρ → e'.IsSmoothOn U →
  TendstoSmoothLocally (l : Filter ι) U (fun n => (D n).frame) e' →
  (∀ x ∈ U, ∃ R > 0, ∃ (C : ℕ → ℝ → ℝ) (κ : ℝ), ∀ᶠ n in (l : Filter ι),
    ((D n).restrict (ball x R)).IsSmooth ∧ ContDiffOn ℝ ∞ (ψ n) (ball x R) ∧
    (∀ N, JetDensityInequalities C N (D n).frame (ball x R) κ (fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n))) ∧
    IntegrableOn (D n).fieldStrengthNormSq (ball x R) ∧ (∫ y in ball x R, (D n).fieldStrengthNormSq y) ≤ κ ∧
    ∀ y ∈ ball x R, ‖(D n).spinor y‖ ≤ κ ∧ ‖ψ n y‖ ≤ κ ∧ ‖selfDualFieldStrength (D n).frame (D n).potential y‖ ≤ κ ∧
      (∀ k, (D n).jetNormSq P k y ≤ fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n) k y) ∧
      ‖sumCovariantDerivSq (D n).frame (associatedConnection ρ (D n).potential) (ψ n) y‖ ≤ κ * (1 + √(fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n) 0 y) *
        √(√(fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n) 0 y)))) →
  (∀ K ⊆ U, IsCompact K → (K ∩ concentrationSet l (fun n => (D n).fieldStrengthNormSq) U).Finite) ∧
  EventuallyJetBoundedLocally P l D (U \ concentrationSet l (fun n => (D n).fieldStrengthNormSq) U) ∧
  (∀ x ∈ U \ concentrationSet l (fun n => (D n).fieldStrengthNormSq) U, ∃ R > 0, ∀ k, ∃ M, ∀ᶠ n in (l : Filter ι),
    ∀ y ∈ ball x R, fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n) k y ≤ M) ∧
  EventuallyJetBoundedPunctured P l D U ∧
  ∀ z ∈ U, ∃ R > 0, ball z R ⊆ U ∧
    (∀ k, ∃ M, ∀ y ∈ ball z R \ {z}, ∀ᶠ n in (l : Filter ι), fieldSpinorJetNormSq ρ (D n).frame (D n).potential (ψ n) k y ≤ M) ∧
    ∃ κ E, BoundedEnergyOnBall l D z R e' κ E

def GlobalConcentrationSetFinite : Prop := ForallSequencesOfBundles fun X _ _ _ _ _ _ _ _ P 𝒜 _ ι l M' _ M c =>
  ConvergentFrameFamily (l : Filter ι) M' M c →
  (∀ a, (∀ K ⊆ 𝒜.chartTarget a, IsCompact K →
      (K ∩ concentrationSet l (fun n => ((M n).localConfiguration (c n) a).fieldStrengthNormSq) (𝒜.chartTarget a)).Finite) ∧
    EventuallyJetBoundedLocally P l (fun n => (M n).localConfiguration (c n) a)
      (𝒜.chartTarget a \ concentrationSet l (fun n => ((M n).localConfiguration (c n) a).fieldStrengthNormSq) (𝒜.chartTarget a))) →
  ∃ S : Finset X, ∀ a, 𝒜.chartTargetOver (↑S) a = concentrationSet l (fun n => ((M n).localConfiguration (c n) a).fieldStrengthNormSq) (𝒜.chartTarget a)

end MonopoleEquations
