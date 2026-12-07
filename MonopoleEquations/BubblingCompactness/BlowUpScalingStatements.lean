import MonopoleEquations.BubblingCompactness.LimitBundleStatements
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

def SumCovariantDerivSqCurvatureHasWeight : Prop := ∀ (r s : ℕ) (ι : Type) (F : FramedScaleFamily ι) (A : ι → GaugePotential r s),
  (∀ n, ContDiffOn ℝ ∞ (A n) (F.domain n)) →
  (∀ i j k, F.HasWeight (fun _ => (0 : Connection ℝ)) (fun n => (F.frame n).structureCoeff i j k) 1 1) →
  (∀ i j, F.HasWeight (fun n => adjointConnection (A n)) (fun n x => fieldStrength (F.frame n) (A n) x i j) 2 2) →
  (∀ a, F.HasWeight (fun n => adjointConnection (A n)) (fun n x => selfDualFieldStrength (F.frame n) (A n) x a) 2 1) →
  ∀ i j, F.HasWeight (fun n => adjointConnection (A n))
    (fun n => sumCovariantDerivSq (F.frame n) (adjointConnection (A n)) fun x => fieldStrength (F.frame n) (A n) x i j) 4 3

def FirstOrderSystemSumCovariantDerivSqHasWeight : Prop := ∀ (ι R W W' : Type) [NormedAddCommGroup R] [InnerProductSpace ℝ R]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
  (F : FramedScaleFamily ι) (ΓR : ι → Connection R) (Γ : ι → Connection W) (Γ' : ι → Connection W') (B : R →L[ℝ] W →L[ℝ] W)
  (f : Fin 4 → Fin 4 → ι → RealFourSpace → R) (γ : Fin 4 → (W →L[ℝ] W')) (γs : Fin 4 → (W' →L[ℝ] W)),
  (∀ n x i u v, Γ n x i (B u v) = B (ΓR n x i u) v + B u (Γ n x i v)) →
  (∀ n, ∀ x ∈ F.domain n, ∀ i j, curvature (F.frame n) (Γ n) x i j = B (f i j n x)) →
  (∀ i j, F.HasWeight ΓR (f i j) 2 2) →
  (∀ i j k, F.HasWeight (fun _ => (0 : Connection ℝ)) (fun n => (F.frame n).structureCoeff i j k) 1 1) →
  (∀ i j v, γs i (γ j v) + γs j (γ i v) = if i = j then (2 : ℝ) • v else 0) →
  (∀ n x i j, (∀ v, Γ' n x i (γ j v) = γ j (Γ n x i v)) ∧ ∀ v, Γ n x i (γs j v) = γs j (Γ' n x i v)) →
  ∀ u w, 1 ≤ w → F.HasWeight Γ u w w →
  (F.HasWeight Γ' (fun n => covariantFirstOrderOperator (F.frame n) (Γ n) γ (u n)) (w + 1) w →
    F.HasWeight Γ (fun n => sumCovariantDerivSq (F.frame n) (Γ n) (u n)) (w + 2) (w + 1)) ∧
  ((∀ n, ContDiffOn ℝ ∞ (Γ' n) (F.domain n)) →
    F.HasWeight Γ (fun n => covariantFirstOrderOperator (F.frame n) (Γ' n) γs (covariantFirstOrderOperator (F.frame n) (Γ n) γ (u n))) (w + 2) (w + 1) →
    F.HasWeight Γ (fun n => sumCovariantDerivSq (F.frame n) (Γ n) (u n)) (w + 2) (w + 1))

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def blowUpMap (e : Frame) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) (y : RealFourSpace) : RealFourSpace :=
  z + lam • e z (leftRightMulCLM (star pq.1) (star pq.2) y)

def LocalConfiguration.blowUp (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) : LocalConfiguration r s V where
  domain := blowUpMap D.frame z lam pq ⁻¹' D.domain
  frame := fun y => (D.frame z ∘L leftRightMulCLM (star pq.1) (star pq.2)).inverse ∘L D.frame (blowUpMap D.frame z lam pq y) ∘L
    leftRightMulCLM (star pq.1) (star pq.2)
  potential := fun y => lam • pullbackPotential D.potential (blowUpMap D.frame z lam pq) (fun _ => leftRightMulCLM (star pq.1) (star pq.2)) y
  spinor := fun y => lam • P.quaternionMul pq.1 (D.spinor (blowUpMap D.frame z lam pq y))

def CovariantJetBlowUpScaling : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
  (U : Set RealFourSpace) (Γ : Connection W) (u : RealFourSpace → W) (z : RealFourSpace) (lam : ℝ) (L O : RealFourSpace →L[ℝ] RealFourSpace), e.IsSmoothOn U →
  ContDiffOn ℝ ∞ Γ U → ContDiffOn ℝ ∞ u U → 0 < lam → L.IsInvertible → (∀ v, ‖O v‖ = ‖v‖) →
  let ψ : RealFourSpace → RealFourSpace := fun y => z + lam • L y
  let e' : Frame := fun y => L.inverse ∘L e (ψ y) ∘L O
  let Γ' : Connection W := fun y i => lam • Γ.pullback ψ (fun _ => O) y i
  e'.IsSmoothOn (ψ ⁻¹' U) ∧ ∀ y, ψ y ∈ U →
    (∀ (k : ℕ) (I : Fin k → Fin 4), iteratedCovariantDerivAlong e' Γ' (List.ofFn I) (u ∘ ψ) y = lam ^ k •
      ∑ J : Fin k → Fin 4, (∏ a, matrixEntry O (J a) (I a)) • iteratedCovariantDerivAlong e Γ (List.ofFn J) u (ψ y)) ∧
    (∀ k, iteratedCovariantDerivNormSq e' Γ' k (u ∘ ψ) y = lam ^ (2 * k) * iteratedCovariantDerivNormSq e Γ k u (ψ y)) ∧
    sumCovariantDerivSq e' Γ' (u ∘ ψ) y = lam ^ 2 • sumCovariantDerivSq e Γ u (ψ y) ∧
    (∀ i j k, e'.structureCoeff i j k y = lam * ∑ a, ∑ b, ∑ m, matrixEntry O a i * matrixEntry O b j * matrixEntry O m k * e.structureCoeff a b m (ψ y)) ∧
    e'.volumeDensity y = |L.det| * e.volumeDensity (ψ y)

def LocalConfigurationBlowUpScaling : Prop := ForallRepresentation fun r s V _ _ P τ => ∀ (D : LocalConfiguration r s V) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ),
  D.IsSmooth → (D.frame z).IsInvertible → 0 < lam → ‖pq.1‖ = 1 → ‖pq.2‖ = 1 →
  (D.blowUp P z lam pq).IsSmooth ∧
  (∀ (S : Set RealFourSpace) (u : RealFourSpace → ℝ), (∫ y in blowUpMap D.frame z lam pq ⁻¹' S, lam ^ 4 * u (blowUpMap D.frame z lam pq y)) =
      D.frame.volumeDensity z * ∫ x in S, u x) ∧
  (∀ (S : Set RealFourSpace) (u : RealFourSpace → ℝ), IntegrableOn (fun y => lam ^ 4 * u (blowUpMap D.frame z lam pq y))
      (blowUpMap D.frame z lam pq ⁻¹' S) ↔ IntegrableOn u S) ∧
  ∀ y, blowUpMap D.frame z lam pq y ∈ D.domain →
    (∀ k, (D.blowUp P z lam pq).jetNormSq P k y = lam ^ (2 * k + 4) * D.jetNormSq P k (blowUpMap D.frame z lam pq y)) ∧
    (D.blowUp P z lam pq).fieldStrengthNormSq y = lam ^ 4 * D.fieldStrengthNormSq (blowUpMap D.frame z lam pq y) ∧
    ‖(D.blowUp P z lam pq).spinor y‖ = lam * ‖D.spinor (blowUpMap D.frame z lam pq y)‖ ∧
    selfDualFieldStrength (D.blowUp P z lam pq).frame (D.blowUp P z lam pq).potential y =
      lam ^ 2 • selfDualTensorMap pq.1 1 (selfDualFieldStrength D.frame D.potential (blowUpMap D.frame z lam pq y)) ∧
    antiSelfDualFieldStrength (D.blowUp P z lam pq).frame (D.blowUp P z lam pq).potential y =
      lam ^ 2 • selfDualTensorMap pq.2 1 (antiSelfDualFieldStrength D.frame D.potential (blowUpMap D.frame z lam pq y)) ∧
    P.curvatureResidual τ (D.blowUp P z lam pq).frame (D.blowUp P z lam pq).potential (D.blowUp P z lam pq).spinor y =
      lam ^ 2 • selfDualTensorMap pq.1 1 (P.curvatureResidual τ D.frame D.potential D.spinor (blowUpMap D.frame z lam pq y)) ∧
    P.chiralOperator (D.blowUp P z lam pq).frame (D.blowUp P z lam pq).potential (D.blowUp P z lam pq).spinor y =
      lam ^ 2 • P.quaternionMul pq.2 (P.chiralOperator D.frame D.potential D.spinor (blowUpMap D.frame z lam pq y)) ∧
    (D.blowUp P z lam pq).chiralSecondOrderResidual P y = lam ^ 3 • P.quaternionMul pq.1 (D.chiralSecondOrderResidual P (blowUpMap D.frame z lam pq y))

def BlowUpFrameTendstoFlat : Prop := (∀ (ι : Type) (l : Ultrafilter ι) (e : ι → Frame) (e' : Frame) (U : Set RealFourSpace)
  (z : ι → RealFourSpace) (z' : RealFourSpace) (lam : ι → ℝ) (O : ι → RealFourSpace →L[ℝ] RealFourSpace), e'.IsSmoothOn U → z' ∈ U →
  TendstoSmoothLocally (l : Filter ι) U e e' → Tendsto z l (𝓝 z') → Tendsto lam l (𝓝 0) → (∀ n v, ‖O n v‖ = ‖v‖) →
  TendstoSmoothLocally (l : Filter ι) univ (fun n y => (e n (z n) ∘L O n).inverse ∘L
    e n (z n + lam n • e n (z n) (O n y)) ∘L O n) Frame.flat ∧
  ∀ ρ > 0, ∀ R : ℝ, ∀ᶠ n in (l : Filter ι), (e n (z n)).IsInvertible ∧
    ∀ y ∈ ball (0 : RealFourSpace) R, z n + lam n • e n (z n) (O n y) ∈ ball z' ρ) ∧
  ∀ (C : ℕ → ℝ → ℝ) (N : ℕ) (e : Frame) (S : Set RealFourSpace) (κ : ℝ) (j : ℕ → RealFourSpace → ℝ) (z : RealFourSpace) (lam : ℝ)
    (L O : RealFourSpace →L[ℝ] RealFourSpace), 0 < lam → L.IsInvertible → (∀ v, ‖O v‖ = ‖v‖) → JetDensityInequalities C N e S κ j →
    JetDensityInequalities C N (fun y => L.inverse ∘L e (z + lam • L y) ∘L O) ((fun y => z + lam • L y) ⁻¹' S)
      (lam * κ) fun k y => lam ^ (2 * k + 4) * j k (z + lam • L y)

def TopologicalChargeEventuallyConst : Prop := ForallGlobalSetting fun _ _ _ _ _ _ _ _ _ _ 𝒜 _ ι l M M' _ =>
  (∀ a, TendstoSmoothLocally (l : Filter ι) (𝒜.chartTarget a) (fun n => (M n).frame a) (M'.frame a)) →
  ∀ᶠ n in (l : Filter ι), ∀ A A', (M n).IsConnection A → M'.IsConnection A' → ∀ f, (M n).topologicalCharge f A = M'.topologicalCharge f A'

end MonopoleEquations
