import MonopoleEquations.WeightedAnalysis.WeightedPuncturedPlane
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace WeightedPuncturedPlane
def halfUnitBump : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
def mollifierKernel (ε : ℝ) (y : ℂ) : ℝ := (ε ^ 2)⁻¹ * halfUnitBump.normed volume (ε⁻¹ • y)
def mollify {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (ε : ℝ) (f : ℂ → W) (z : ℂ) : W :=
  ∫ y, mollifierKernel ε y • f (z - y)
def IsSmoothSupportedIn {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (K : Set ℂ) (f : ℂ → W) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ K
end WeightedPuncturedPlane
open WeightedPuncturedPlane

def FlatConvolutionProperties : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ ε > (0 : ℝ), ∀ (K : Set ℂ),
  (∀ f : ℂ → W, IsSmoothSupportedIn K f → IsSmoothSupportedIn (cthickening ε K) (mollify ε f) ∧
    (∀ z v, fderiv ℝ (mollify ε f) z v = mollify ε (fun w => fderiv ℝ f w v) z) ∧
    (∀ j z, ‖iteratedFDeriv ℝ j (mollify ε f) z‖ ^ 2 ≤ ∫ y, mollifierKernel ε y * ‖iteratedFDeriv ℝ j f (z - y)‖ ^ 2) ∧
    (∀ C, (∀ w, ‖fderiv ℝ f w‖ ≤ C) → ∀ z, ‖mollify ε f z - f z‖ ≤ ε * C) ∧
    (∀ z, mollify ε (fun w => f (-w)) z = mollify ε f (-z)) ∧ (∀ c : ℝ, mollify ε (c • f) = c • mollify ε f) ∧
    (∀ g : ℂ → W, IsSmoothSupportedIn K g → mollify ε (f + g) = mollify ε f + mollify ε g ∧ ∫ z, ⟪mollify ε f z, g z⟫ = ∫ z, ⟪f z, mollify ε g z⟫) ∧
    ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
      ∀ (L : W →L[ℝ] W') z, mollify ε (fun w => L (f w)) z = L (mollify ε f z)) ∧
  (∀ j, ∃ C, ∀ f : ℂ → W, IsSmoothSupportedIn K f → ∀ z, ‖iteratedFDeriv ℝ j (mollify ε f) z‖ ^ 2 ≤ C * ∫ w, ‖f w‖ ^ 2) ∧
  (∀ y, 0 ≤ mollifierKernel ε y ∧ mollifierKernel ε (-y) = mollifierKernel ε y ∧ (ε ≤ ‖y‖ → mollifierKernel ε y = 0)) ∧ Continuous (mollifierKernel ε) ∧ ∫ y, mollifierKernel ε y = 1
def ExistsAdmissibleThickening : Prop := ∀ K : Set ℂ, IsCompact K → K ⊆ originComplement → ∃ ε₀ > (0 : ℝ), cthickening ε₀ K ⊆ originComplement ∧
  ∀ z ∈ cthickening ε₀ K, ε₀ ≤ lengthScale z / 8
def MollifierWeightedBound : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (m : ℂ → ℝ) (p : ℝ) (k : ℕ), IsWeight m → ∃ C, ∀ (K : Set ℂ) (ε : ℝ), 0 < ε →
  IsCompact K → cthickening ε K ⊆ originComplement → (∀ z ∈ cthickening ε K, ε ≤ lengthScale z / 8) → ∀ f : ℂ → W, IsSmoothSupportedIn K f →
    weightedNormSq p k (fun z => m z • mollify ε f z) ≤ C * weightedNormSq p k fun z => m z • f z
def MollifierCommutatorSmall : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (K : Set ℂ) (B : ℂ → W →L[ℝ] W') (m m' : ℂ → ℝ) (p : ℝ) (k : ℕ), IsCompact K →
  K ⊆ originComplement → ContDiffOn ℝ ∞ B originComplement → IsWeight m → IsWeight m' → ∀ δ > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
    ∀ f : ℂ → W, IsSmoothSupportedIn K f →
      weightedNormSq p k (fun z => m z • (B z (mollify ε f z) - mollify ε (fun w => B w (f w)) z)) ≤ δ * weightedNormSq p k fun z => m' z • f z
def StandardScaleExistsMollifiers : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (σ : W →L[ℝ] W) (s : InnerProductScale (rapidEquivariantSubmodule σ)), IsStandardScale s →
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (σ' : W' →L[ℝ] W') (s' : InnerProductScale (rapidEquivariantSubmodule σ')), IsStandardScale s' →
  ∀ (P : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ') γ B, RepresentsFirstOrderOperator P γ B → IsScaledDerivBounded 0 B →
  ∃ J Js J' Js', InnerProductScale.IsAdaptedMollifier s s' P J Js J' Js'
def WeightedEllipticEstimate : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (σ : W →L[ℝ] W) (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W'), IsOrthonormalAnticommuting γ →
  IsScaledDerivBounded 0 B → ∀ (p : ℝ) (k : ℕ),
  (∃ C, ∀ f : ℂ → W, IsRapidlyDecaying f → weightedNormSq p (k + 1) f ≤ C * (weightedNormSq p k (firstOrderOperator γ B f) + weightedNormSq p 0 f)) ∧
  (IsGloballyCoercive σ γ B → ∃ C, ∀ f ∈ rapidEquivariantSubmodule σ, weightedNormSq p (k + 1) f ≤ C * (weightedNormSq p k (firstOrderOperator γ B f) + weightedNormSq (p - 1) 0 f))
def DecayImprovement : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (σ : W →L[ℝ] W) (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W'), IsOrthonormalAnticommuting γ →
  IsScaledDerivBounded 0 B → IsGloballyCoercive σ γ B → ∀ (f : ℂ → W) (p₀ : ℝ), ContDiffOn ℝ ∞ f originComplement → (∀ z ∈ originComplement, f z = σ (f (-z))) →
  Integrable (weightedNormIntegrand p₀ 0 f) → IsRapidlyDecaying (firstOrderOperator γ B f) → IsRapidlyDecaying f
def CoerciveGluingPerturbation : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (σ : W →L[ℝ] W) (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W'), IsScaledDerivBounded 0 B →
  (IsCoerciveOn innerDisk σ γ B → IsCoerciveOn outsideUnitDisk σ γ B → IsGloballyCoercive σ γ B) ∧
  (∀ (S : Set ℂ) (B' : ℂ → W →L[ℝ] W'), IsScaledDerivBounded 0 B' →
    (∀ ε > (0 : ℝ), ∃ R, ∀ z ∈ originComplement, z ∈ S → R < slowWeight z → ‖B z - B' z‖ ≤ ε) → IsCoerciveOn S σ γ B → IsCoerciveOn S σ γ B')
def GradientTypeCoercive : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (σ : W →L[ℝ] W) (γ : Fin 2 → W →L[ℝ] W') (γs : Fin 2 → W' →L[ℝ] W)
  (B : ℂ → W →L[ℝ] W') (η : ℝ), 0 < η → IsScaledDerivBounded 0 B → (∀ i, IsAdjointPair (γ i) (γs i)) →
  (∀ i j, γs i ∘L γ j = if i = j then 1 else 0) →
  (∀ ε > (0 : ℝ), ∃ R, ∀ z ∈ originComplement, z ∈ innerDisk → R < slowWeight z →
    ‖(z.re / ‖z‖) • γs 0 ∘L B z + (z.im / ‖z‖) • γs 1 ∘L B z - η • (1 : W →L[ℝ] W)‖ ≤ ε) →
  (∀ z ∈ outsideUnitDisk, γs 0 ∘L B z = -(Real.tanh z.re / 2) • (1 : W →L[ℝ] W) ∧
    γs 1 ∘L B z = -(Real.tanh z.im / 2) • (1 : W →L[ℝ] W)) → IsOrthonormalAnticommuting γ ∧ IsGloballyCoercive σ γ B
def HalfCircleTwistedEstimate : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ σ S : W →L[ℝ] W, (∀ v, σ (NormedSpace.exp (Real.pi • S) v) = v → v = 0) →
  ∃ C, ∀ u : ℝ → W, ContDiff ℝ 1 u → u 0 = σ (u Real.pi) →
    ‖u 0‖ ^ 2 ≤ C * ∫ θ in (0 : ℝ)..Real.pi, ‖deriv u θ - S (u θ)‖ ^ 2
def CylinderModelCoercive : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ σ J Λ : W →L[ℝ] W, IsNondegenerateCylinderModel σ J Λ → ∃ c > (0 : ℝ), ∀ e : ℝ, ∀ f ∈ rapidEquivariantSubmodule σ,
  (∀ z, 1 / 2 ≤ ‖z‖ → f z = 0) →
  c * weightedNormSq 0 0 f ≤ weightedNormSq 0 0 fun z => e • fderiv ℝ f z z - J (fderiv ℝ f z (Complex.I * z)) + Λ (f z)
def CoerciveOnInnerDisk : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (σ J Λ : W →L[ℝ] W) (σ' : W' →L[ℝ] W') (γ : Fin 2 → W →L[ℝ] W')
  (γs : Fin 2 → W' →L[ℝ] W) (B : ℂ → W →L[ℝ] W') (Bs : ℂ → W' →L[ℝ] W), IsNondegenerateCylinderModel σ J Λ →
  (∀ i, IsAdjointPair (γ i) (γs i)) → γs 0 ∘L γ 0 = 1 → γ 0 ∘L γs 0 = 1 → γ 1 = -γ 0 ∘L J → σ ∘L J = J ∘L σ →
  γ 0 ∘L σ = -σ' ∘L γ 0 → IsScaledDerivBounded 0 B → IsScaledDerivBounded 0 Bs → (∀ z ∈ originComplement, IsAdjointPair (B z) (Bs z)) →
  (∀ ε > (0 : ℝ), ∃ R, ∀ z ∈ originComplement, z ∈ innerDisk → R < slowWeight z → ‖B z - γ 0 ∘L angularRotation J z ∘L Λ‖ ≤ ε) →
  IsOrthonormalAnticommuting γ ∧ IsOrthonormalAnticommuting (fun i => -γs i) ∧ IsCoerciveOn innerDisk σ γ B ∧ IsCoerciveOn innerDisk σ' (fun i => -γs i) (adjointZerothOrderTerm γs Bs)
def CoerciveOutsideUnitDisk : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (σ : W →L[ℝ] W) (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W')
  (M : W →L[ℝ] W'), IsScaledDerivBounded 0 B → Function.Injective M → (∀ i v w, ⟪γ i v, M w⟫ = ⟪γ i w, M v⟫) →
  (∀ z ∈ outsideUnitDisk, ∀ v, ⟪B z v - M v, M v⟫ = 0) → IsCoerciveOn outsideUnitDisk σ γ B
def WeightedL2BoundTwoEnds : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ η > (0 : ℝ), ∃ C, ∀ f : ℂ → W, IsRapidlyDecaying f →
  weightedNormSq 0 0 f ≤ C * ((∫ z in {z : ℂ | ‖z‖ < 1 / 4}, ‖fderiv ℝ f z z + η • f z‖ ^ 2 / lengthScale z ^ 2) +
    (∫ z in outsideUnitDisk, (‖fderiv ℝ f z 1 - (Real.tanh z.re / 2) • f z‖ ^ 2 +
      ‖fderiv ℝ f z Complex.I - (Real.tanh z.im / 2) • f z‖ ^ 2)) +
    ∫ z in {z : ℂ | 1 / 8 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}, ‖f z‖ ^ 2)
def StandardScaleElliptic : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (σ : W →L[ℝ] W) (s : InnerProductScale (rapidEquivariantSubmodule σ)), IsStandardScale s →
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (σ' : W' →L[ℝ] W') (s' : InnerProductScale (rapidEquivariantSubmodule σ')), IsStandardScale s' →
  s.IsAdmissible ∧ ∀ (P : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ') γ B, RepresentsFirstOrderOperator P γ B → IsScaledDerivBounded 0 B →
  IsOrthonormalAnticommuting γ → IsGloballyCoercive σ γ B →
  (∀ k, ∃ C, ∀ u, s.levelNorm (k + 1) u ≤ C * (s'.levelNorm k (P u) + s.levelNorm k u)) ∧
  (∀ k (x : s.CompletedLevel (k + 1)) (y : s'.CompletedLevel (k + 1)), s.continuousExtension s' (k + 1) k P x = s'.inclusion (k + 1) k y →
    ∃ z : s.CompletedLevel (k + 2), s.inclusion (k + 2) (k + 1) z = x) ∧
  ∀ (Ps : rapidEquivariantSubmodule σ' →ₗ[ℝ] rapidEquivariantSubmodule σ) γ' B', RepresentsFirstOrderOperator Ps γ' B' → IsScaledDerivBounded 0 B' → IsOrthonormalAnticommuting γ' → IsGloballyCoercive σ' γ' B' →
    (∀ u v, s'.innerForm 0 (P u) v = s.innerForm 0 u (Ps v)) → InnerProductScale.IsElliptic s s' P Ps ∧ InnerProductScale.HasEllipticRegularity s s' 1 P
def HalfCircleInnerProductBound : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ R : W →L[ℝ] W, (∀ v, ‖R v‖ = ‖v‖) →
  (∀ w, (∀ p, R p = p → ⟪p, w⟫ = 0) → ‖w‖ ≤ ‖R w - w‖) → ∀ v w : ℝ → W, ContDiff ℝ 1 v → Continuous w →
  v 0 = R (v Real.pi) → (∀ p, R p = p → ∫ θ in (0 : ℝ)..Real.pi, ⟪p, w θ⟫ = 0) →
  (∫ θ in (0 : ℝ)..Real.pi, ⟪v θ, w θ⟫) ^ 2 ≤
    40 * (∫ θ in (0 : ℝ)..Real.pi, ‖deriv v θ‖ ^ 2) * ∫ θ in (0 : ℝ)..Real.pi, ‖w θ‖ ^ 2
end MonopoleEquations
