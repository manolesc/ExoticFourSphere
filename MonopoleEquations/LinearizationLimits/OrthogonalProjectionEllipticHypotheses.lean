import MonopoleEquations.ThickenedFiniteIndexSystems.LevelCompletion
import MonopoleEquations.SectionSpacesAndFibreAlgebras.AtlasJetNormScale
import MonopoleEquations.BubblingCompactness.GaugeConvergenceStatements
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

section
variable {S : Type} [AddCommGroup S] [Module ℝ S]
structure InnerProductScale.IsOrthogonalProjection (σ : InnerProductScale S) (A : Set S) (T Q : S →ₗ[ℝ] S) : Prop where
  idempotent : ∀ u, Q (Q u) = Q u
  isSymmetric : ∀ u v, σ.innerForm 0 (Q u) v = σ.innerForm 0 u (Q v)
  apply_of_mem : ∀ a ∈ A, Q a = a
  apply_of_apply_mem : ∀ f, T f ∈ A → Q f = f
  apply_eq_zero_of_orthogonal : ∀ y, (∀ a ∈ A, σ.innerForm 0 y a = 0) → Q y = 0
  apply_smoothing_comm : ∀ u, Q (T u) = T (Q u)
  bounded_preserves_range : ∀ K : S →ₗ[ℝ] S, σ.IsBoundedLinear σ 0 0 K → (∀ a ∈ A, Q (K a) = K a) → ∀ u, Q u = u → Q (K u) = K u
  comm_of_adjoint_preserves : ∀ K Ks : S →ₗ[ℝ] S, σ.IsBoundedLinear σ 0 0 K → σ.IsBoundedLinear σ 0 0 Ks → (∀ u v, σ.innerForm 0 (K u) v = σ.innerForm 0 u (Ks v)) →
    (∀ a ∈ A, Q (K a) = K a ∧ Q (Ks a) = Ks a) → ∀ u, Q (K u) = K (Q u)
end

def ExistsSmoothOrthogonalProjection : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (A : Set S) (T : S →ₗ[ℝ] S), σ.IsAdmissible → Function.Bijective T →
  (∀ u v, σ.innerForm 0 (T u) v = σ.innerForm 0 u (T v)) → (∀ k, σ.IsBoundedLinear σ k (k + 1) T) → (∀ a ∈ A, T a ∈ A) →
  ∃ Q, σ.IsOrthogonalProjection A T Q

def SubmoduleGeEllipticRangeEqTop : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S' : Type) [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S'),
  ∀ (P : S →ₗ[ℝ] S') (Ps : S' →ₗ[ℝ] S), σ.IsAdmissible → σ'.IsAdmissible →
  InnerProductScale.IsElliptic σ σ' P Ps → ∀ E : Submodule ℝ S', LinearMap.range P ≤ E →
  ((∀ y, (∀ e ∈ E, σ'.innerForm 0 y e = 0) → y = 0) → E = ⊤) ∧
  ∀ A : Set S', (∀ y, (∀ e ∈ E, σ'.innerForm 0 y e = 0) → (∀ a ∈ A, σ'.innerForm 0 y a = 0) → y = 0) →
    ∃ F : Finset S', (↑F : Set S') ⊆ A ∧ E ⊔ Submodule.span ℝ (↑F : Set S') = ⊤

def ExistsEllipticResolvent : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S' : Type) [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S'),
  ∀ (P : S →ₗ[ℝ] S') (Ps : S' →ₗ[ℝ] S) (m : ℝ), σ.IsAdmissible → σ'.IsAdmissible →
  InnerProductScale.IsElliptic σ σ' P Ps → 0 < m → InnerProductScale.HasEllipticRegularity σ σ 2 (m • LinearMap.id + Ps ∘ₗ P) ∧
  ∃ T : S →ₗ[ℝ] S, (∀ u, T (m • u + Ps (P u)) = u) ∧ (∀ f, m • T f + Ps (P (T f)) = f) ∧
    (∀ k, σ.IsBoundedLinear σ k (k + 2) T) ∧ InnerProductScale.IsOrderZeroWithAdjoint σ σ T T ∧ InnerProductScale.IsOrderZeroWithAdjoint σ' σ (T ∘ₗ Ps) (P ∘ₗ T) ∧
    ∀ f, m * σ.levelNorm 0 (T f) ≤ σ.levelNorm 0 f ∧ m * σ'.levelNorm 0 (P (T f)) ^ 2 ≤ σ.levelNorm 0 f ^ 2

def OrderZeroOperatorCalculus : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S' : Type) [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S'),
  ∀ (K : S →ₗ[ℝ] S') (Ks : S' →ₗ[ℝ] S), InnerProductScale.IsOrderZeroWithAdjoint σ σ' K Ks →
  InnerProductScale.IsOrderZeroWithAdjoint σ' σ Ks K ∧ InnerProductScale.IsOrderZeroWithAdjoint σ σ' 0 0 ∧ InnerProductScale.IsOrderZeroWithAdjoint σ σ LinearMap.id LinearMap.id ∧
  (∀ c : ℝ, InnerProductScale.IsOrderZeroWithAdjoint σ σ' (c • K) (c • Ks)) ∧
  (∀ K' Ks', InnerProductScale.IsOrderZeroWithAdjoint σ σ' K' Ks' → InnerProductScale.IsOrderZeroWithAdjoint σ σ' (K + K') (Ks + Ks') ∧ InnerProductScale.IsOrderZeroWithAdjoint σ σ' (K - K') (Ks - Ks')) ∧
  ∀ (S'' : Type) [AddCommGroup S''] [Module ℝ S''] (σ'' : InnerProductScale S''),
  ∀ (R : S' →ₗ[ℝ] S'') Rs, InnerProductScale.IsOrderZeroWithAdjoint σ' σ'' R Rs → InnerProductScale.IsOrderZeroWithAdjoint σ σ'' (R ∘ₗ K) (Ks ∘ₗ Rs)

def firstOrderOperatorWithPotential {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (e : Frame) (γ : Fin 4 → W →L[ℝ] W') (b : RealFourSpace → W →L[ℝ] W') (f : RealFourSpace → W)
    (x : RealFourSpace) : W' := ∑ i, γ i (e.directionalDeriv i f x) + b x (f x)

def EventuallySmoothNear {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (l : Filter ι) (f : ι → RealFourSpace → W)
    (U : Set RealFourSpace) : Prop := ∀ x ∈ U, ∃ ρ > 0, ∀ᶠ n in l, ContDiffOn ℝ ∞ (f n) (ball x ρ)

def InteriorEllipticRegularity : Prop :=
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (ι : Type) (l : Filter ι) (U : Set RealFourSpace) (e : ι → Frame) (e' : Frame)
  (γ : Fin 4 → W →L[ℝ] W') (b : ι → RealFourSpace → W →L[ℝ] W') (b' : RealFourSpace → W →L[ℝ] W') (f : ι → RealFourSpace → W),
  (∀ i j v w, ⟪γ i v, γ j w⟫ + ⟪γ j v, γ i w⟫ = if i = j then 2 * ⟪v, w⟫ else 0) → e'.IsSmoothOn U →
  TendstoSmoothLocally l U e e' → TendstoSmoothLocally l U b b' → EventuallySmoothNear l f U →
  (LocallyUniformContDiffBounded l U (fun n => firstOrderOperatorWithPotential (e n) γ (b n) (f n)) →
    (∀ K ⊆ U, IsCompact K → ∃ C, ∀ᶠ n in l, (∫ x in K, ‖f n x‖ ^ 2) ≤ C) → LocallyUniformContDiffBounded l U f) ∧
  ∀ f' : RealFourSpace → W, ContDiffOn ℝ ∞ f' U → TendstoSmoothLocally l U (fun n => firstOrderOperatorWithPotential (e n) γ (b n) (f n)) (firstOrderOperatorWithPotential e' γ b' f') →
    (∀ K ⊆ U, IsCompact K → Tendsto (fun n => ∫ x in K, ‖f n x - f' x‖ ^ 2) l (𝓝 0)) → TendstoSmoothLocally l U f f'

def LocallyNullOfBoundedWeaklyNull : Prop :=
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (ι : Type) (l : Filter ι) (U : Set RealFourSpace) (f : ι → RealFourSpace → W), IsOpen U →
  EventuallySmoothNear l f U → (∀ K ⊆ U, IsCompact K → ∃ C, ∀ᶠ n in l, integralJetNormSq K 1 (f n) ≤ C) →
  (∀ φ : RealFourSpace → W, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    Tendsto (fun n => ∫ x in tsupport φ, ⟪f n x, φ x⟫) l (𝓝 0)) →
  ∀ K ⊆ U, IsCompact K → Tendsto (fun n => ∫ x in K, ‖f n x‖ ^ 2) l (𝓝 0)

def CovariantBallEstimate : Prop := ∀ K R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (z : RealFourSpace),
  e.IsSmoothOn (ball z (3 * R)) → FrameBoundedOn e (ball z (3 * R)) 0 K → Γ.IsMetricOn (ball z (3 * R)) →
  ContDiffOn ℝ ∞ u (ball z (3 * R)) →
  (∫ x in ball z R, ‖u x‖ ^ 4) ≤ C * (∫ x in ball z (2 * R), ‖u x‖ ^ 2 + ‖covariantDeriv e Γ u x‖ ^ 2) ^ 2 ∧
  ∀ ρ ∈ Ioc 0 R, (∫ x in ball z ρ, ‖u x‖ ^ 2) ≤
    C * ρ ^ 2 * ∫ x in ball z (2 * R), ‖u x‖ ^ 2 + ‖covariantDeriv e Γ u x‖ ^ 2

end MonopoleEquations
