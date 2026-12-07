import MonopoleEquations.ConnectionsAndCurvature.CurvatureIdentities
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations

section
variable (W W' W'' : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']

def cotangentTensorPowCons (k : ℕ) : CotangentTensorPow (k + 1) W →L[ℝ] CotangentTensor (CotangentTensorPow k W) :=
  piLpCLM fun i => piLpCLM fun I => piLpProj W (Fin.cons i I : Fin (k + 1) → Fin 4)

def cotangentTensorPowAppend (k l : ℕ) : CotangentTensorPow (k + l) W →L[ℝ] CotangentTensorPow k (CotangentTensorPow l W) :=
  piLpCLM fun I => piLpCLM fun J => piLpProj W (Fin.append I J)

def cotangentTensorPowSnoc (k : ℕ) : CotangentTensorPow (k + 1) W →L[ℝ] CotangentTensorPow k (CotangentTensor W) :=
  piLpCLM fun I => piLpCLM fun j => piLpProj W (Fin.snoc (α := fun _ => Fin 4) I j)

variable {W W' W''}

def IsParallelBilinear (U : Set RealFourSpace) (Γ : Connection W) (Γ' : Connection W') (Γ'' : Connection W'')
    (β : W →L[ℝ] W' →L[ℝ] W'') : Prop :=
  ∀ x ∈ U, ∀ i v w, Γ'' x i (β v w) = β (Γ x i v) w + β v (Γ' x i w)
end

structure CotangentTensorPowRebracketing : Prop where
  norm_eq_and_surjective : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (k l : ℕ),
    (∀ w, ‖cotangentTensorPowCons W k w‖ = ‖w‖) ∧ (∀ w, ‖cotangentTensorPowSnoc W k w‖ = ‖w‖) ∧ (∀ w, ‖cotangentTensorPowAppend W k l w‖ = ‖w‖) ∧
    Function.Surjective (cotangentTensorPowCons W k) ∧ Function.Surjective (cotangentTensorPowSnoc W k) ∧
    Function.Surjective (cotangentTensorPowAppend W k l)
  isParallel : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (U : Set RealFourSpace)
    (Γ : Connection W) (k l : ℕ),
    IsParallel e U (Γ.cotangentTensorPow e (k + 1)) ((Γ.cotangentTensorPow e k).cotangentTensor e) (fun _ => cotangentTensorPowCons W k) ∧
    IsParallel e U (Γ.cotangentTensorPow e (k + 1)) ((Γ.cotangentTensor e).cotangentTensorPow e k) (fun _ => cotangentTensorPowSnoc W k) ∧
    IsParallel e U (Γ.cotangentTensorPow e (k + l)) ((Γ.cotangentTensorPow e l).cotangentTensorPow e k) fun _ => cotangentTensorPowAppend W k l
  cons_iteratedCovariantDerivTensor_succ : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W)
    (u : RealFourSpace → W) (k : ℕ) x, cotangentTensorPowCons W k (iteratedCovariantDerivTensor e Γ (k + 1) u x) = covariantDeriv e (Γ.cotangentTensorPow e k) (iteratedCovariantDerivTensor e Γ k u) x
  iteratedCovariantDeriv_snoc_and_append : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    {Γ : Connection W} {u : RealFourSpace → W}, e.IsSmoothOn U → ContDiffOn ℝ ∞ Γ U → ContDiffOn ℝ ∞ u U → ∀ x ∈ U,
    ∀ k l, cotangentTensorPowSnoc W k (iteratedCovariantDerivTensor e Γ (k + 1) u x) = iteratedCovariantDerivTensor e (Γ.cotangentTensor e) k (covariantDeriv e Γ u) x ∧
      cotangentTensorPowAppend W k l (iteratedCovariantDerivTensor e Γ (k + l) u x) = iteratedCovariantDerivTensor e (Γ.cotangentTensorPow e l) k (iteratedCovariantDerivTensor e Γ l u) x

structure BilinearProductRule : Prop where
  covariantDerivAlong_bilinear : ∀ {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] {e : Frame}
    {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'} {Γ'' : Connection W''} {β : W →L[ℝ] W' →L[ℝ] W''}
    {u : RealFourSpace → W} {v : RealFourSpace → W'}, IsParallelBilinear U Γ Γ' Γ'' β → ∀ x ∈ U, DifferentiableAt ℝ u x →
    DifferentiableAt ℝ v x → ∀ i, covariantDerivAlong e Γ'' i (fun y => β (u y) (v y)) x =
      β (covariantDerivAlong e Γ i u x) (v x) + β (u x) (covariantDerivAlong e Γ' i v x)
  norm_iteratedCovariantDerivTensor_bilinear_le : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W'']
    [InnerProductSpace ℝ W''] {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'} {Γ'' : Connection W''}
    {β : W →L[ℝ] W' →L[ℝ] W''} {u : RealFourSpace → W} {v : RealFourSpace → W'}, e.IsSmoothOn U → ContDiffOn ℝ ∞ Γ U →
    ContDiffOn ℝ ∞ Γ' U → IsParallelBilinear U Γ Γ' Γ'' β → ContDiffOn ℝ ∞ u U → ContDiffOn ℝ ∞ v U →
    ∀ x ∈ U, ‖iteratedCovariantDerivTensor e Γ'' k (fun y => β (u y) (v y)) x‖ ≤
        C * ‖β‖ * ∑ j ∈ Finset.range (k + 1), ‖iteratedCovariantDerivTensor e Γ j u x‖ * ‖iteratedCovariantDerivTensor e Γ' (k - j) v x‖ ∧
      ‖iteratedCovariantDerivTensor e Γ'' k (fun y => β (u y) (v y)) x - iteratedTensorMap k 1 (β (u x)) (iteratedCovariantDerivTensor e Γ' k v x)‖ ≤
        C * ‖β‖ * ∑ j ∈ Finset.range k, ‖iteratedCovariantDerivTensor e Γ (j + 1) u x‖ * ‖iteratedCovariantDerivTensor e Γ' (k - 1 - j) v x‖
  traceSecondCovariantDeriv_bilinear : ∀ {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] {e : Frame}
    {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'} {Γ'' : Connection W''} {β : W →L[ℝ] W' →L[ℝ] W''}
    {u : RealFourSpace → W} {v : RealFourSpace → W'}, e.IsSmoothOn U → ContDiffOn ℝ ∞ Γ U → ContDiffOn ℝ ∞ Γ' U →
    IsParallelBilinear U Γ Γ' Γ'' β → ContDiffOn ℝ ∞ u U → ContDiffOn ℝ ∞ v U → ∀ x ∈ U,
    divCovariantDeriv e Γ'' (fun y => β (u y) (v y)) x = β (divCovariantDeriv e Γ u x) (v x) + β (u x) (divCovariantDeriv e Γ' v x) +
      (2 : ℝ) • ∑ i, β (MonopoleEquations.covariantDerivAlong e Γ i u x) (MonopoleEquations.covariantDerivAlong e Γ' i v x)

structure FirstOrderOperatorIdentities : Prop where
  neg_firstOrderOperator_comp_eq : ∀ {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'} {γ γs}
    {u : RealFourSpace → W}, e.IsSmoothOn U → Γ.IsMetricOn U → Γ'.IsMetricOn U → HasParallelAnticommutingSymbol e U Γ Γ' γ γs →
    ContDiffOn ℝ ∞ u U → ∀ x ∈ U, -covariantFirstOrderOperator e Γ' γs (covariantFirstOrderOperator e Γ γ u) x =
      -divCovariantDeriv e Γ u x - (1 / 2 : ℝ) • ∑ i, ∑ j, γs i (γ j (curvature e Γ x i j (u x)))
  hasParallelAnticommutingSymbol_symm : ∀ {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'} {γ γs},
    Γ.IsMetricOn U → Γ'.IsMetricOn U → HasParallelAnticommutingSymbol e U Γ Γ' γ γs → HasParallelAnticommutingSymbol e U Γ' Γ γs γ
  hasParallelAnticommutingSymbol_cotangentTensor : ∀ {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'} {γ γs},
    HasParallelAnticommutingSymbol e U Γ Γ' γ γs →
    HasParallelAnticommutingSymbol e U (Γ.cotangentTensor e) (Γ'.cotangentTensor e) (fun i => pullbackTensorMap 1 (γ i)) (fun i => pullbackTensorMap 1 (γs i)) ∧
    ∀ k, HasParallelAnticommutingSymbol e U (Γ.cotangentTensorPow e k) (Γ'.cotangentTensorPow e k) (fun i => iteratedTensorMap k 1 (γ i)) fun i => iteratedTensorMap k 1 (γs i)
  hasParallelAnticommutingSymbol_orthogonalSum : ∀ {W₁ W₁' W₂ W₂' : Type} [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
    [NormedAddCommGroup W₁'] [InnerProductSpace ℝ W₁'] [NormedAddCommGroup W₂]
    [InnerProductSpace ℝ W₂] [NormedAddCommGroup W₂'] [InnerProductSpace ℝ W₂'] {e : Frame}
    {U : Set RealFourSpace} {Γ₁ : Connection W₁} {Γ₁' : Connection W₁'} {Γ₂ : Connection W₂} {Γ₂' : Connection W₂'} {γ₁ γs₁ γ₂ γs₂},
    HasParallelAnticommutingSymbol e U Γ₁ Γ₁' γ₁ γs₁ → HasParallelAnticommutingSymbol e U Γ₂ Γ₂' γ₂ γs₂ →
    HasParallelAnticommutingSymbol e U (Γ₁.orthogonalSum Γ₂) (Γ₁'.orthogonalSum Γ₂')
      (fun i => orthogonalSumProd (γ₁ i ∘L orthogonalSumFst W₁ W₂) (γ₂ i ∘L orthogonalSumSnd W₁ W₂))
      fun i => orthogonalSumProd (γs₁ i ∘L orthogonalSumFst W₁' W₂') (γs₂ i ∘L orthogonalSumSnd W₁' W₂')
  covariantFirstOrderOperator_comm : ∀ {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'} {γ γs}
    {u : RealFourSpace → W}, e.IsSmoothOn U → ContDiffOn ℝ ∞ Γ U → HasParallelAnticommutingSymbol e U Γ Γ' γ γs →
    ContDiffOn ℝ ∞ u U → ∀ x ∈ U, ∀ k,
    covariantFirstOrderOperator e (Γ.cotangentTensor e) (fun i => pullbackTensorMap 1 (γ i)) (covariantDeriv e Γ u) x k =
      covariantDerivAlong e Γ' k (covariantFirstOrderOperator e Γ γ u) x + ∑ i, γ i (curvature e Γ x i k (u x))
  divergence_inner_eq : ∀ {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'} {γ γs}
    {u : RealFourSpace → W} {v : RealFourSpace → W'}, Γ.IsMetricOn U → Γ'.IsMetricOn U → HasParallelAnticommutingSymbol e U Γ Γ' γ γs → ∀ x ∈ U,
    DifferentiableAt ℝ u x → DifferentiableAt ℝ v x →
    divergence e (0 : Connection ℝ) (fun y => WithLp.toLp 2 fun i => ⟪γ i (u y), v y⟫) x =
      ⟪covariantFirstOrderOperator e Γ γ u x, v x⟫ + ⟪u x, covariantFirstOrderOperator e Γ' γs v x⟫

structure ScalarIdentities : Prop where
  divergence_inner : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    {Γ : Connection W} {u : RealFourSpace → W} {w : RealFourSpace → CotangentTensor W}, Γ.IsMetricOn U → ∀ x ∈ U, DifferentiableAt ℝ u x →
    DifferentiableAt ℝ w x → divergence e (0 : Connection ℝ) (fun y => WithLp.toLp 2 fun i => ⟪u y, w y i⟫) x =
      ⟪covariantDeriv e Γ u x, w x⟫ + ⟪u x, divergence e Γ w x⟫
  divergence_smul : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {Γ : Connection W}
    {φ : RealFourSpace → ℝ} {w : RealFourSpace → CotangentTensor W} {x}, DifferentiableAt ℝ φ x → DifferentiableAt ℝ w x →
    divergence e Γ (fun y => φ y • w y) x = ∑ i, e.directionalDeriv i φ x • w x i + φ x • divergence e Γ w x
  divCovariantDeriv_inner : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    {Γ : Connection W} {u v : RealFourSpace → W}, e.IsSmoothOn U → Γ.IsMetricOn U → ContDiffOn ℝ ∞ u U →
    ContDiffOn ℝ ∞ v U → ∀ x ∈ U, divCovariantDeriv e (0 : Connection ℝ) (fun y => ⟪u y, v y⟫) x =
      ⟪divCovariantDeriv e Γ u x, v x⟫ + ⟪u x, divCovariantDeriv e Γ v x⟫ + 2 * ⟪covariantDeriv e Γ u x, covariantDeriv e Γ v x⟫
  traceSecondCovariantDeriv_normSq : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    {Γ : Connection W} {u : RealFourSpace → W}, e.IsSmoothOn U → Γ.IsMetricOn U → ContDiffOn ℝ ∞ u U → ∀ x ∈ U,
    divCovariantDeriv e (0 : Connection ℝ) (fun y => ‖u y‖ ^ 2) x = 2 * ⟪divCovariantDeriv e Γ u x, u x⟫ + 2 * ‖covariantDeriv e Γ u x‖ ^ 2
  norm_covariantDeriv_normSq_le : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    {Γ : Connection W} {u : RealFourSpace → W}, Γ.IsMetricOn U → ∀ x ∈ U, DifferentiableAt ℝ u x →
    ‖covariantDeriv e (0 : Connection ℝ) (fun y => ‖u y‖ ^ 2) x‖ ≤ 2 * ‖u x‖ * ‖covariantDeriv e Γ u x‖
  traceSecondCovariantDeriv_comp : ∀ {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ} {F : ℝ → ℝ}, e.IsSmoothOn U →
    ContDiffOn ℝ ∞ f U → ∀ x ∈ U, ContDiffAt ℝ 2 F (f x) → divCovariantDeriv e (0 : Connection ℝ) (fun y => F (f y)) x =
      deriv F (f x) * divCovariantDeriv e (0 : Connection ℝ) f x + deriv (deriv F) (f x) * ‖covariantDeriv e (0 : Connection ℝ) f x‖ ^ 2
  traceSecondCovariantDeriv_eq_divergence : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    {Γ : Connection W} {u : RealFourSpace → W}, e.IsSmoothOn U → ContDiffOn ℝ ∞ Γ U → ContDiffOn ℝ ∞ u U → ∀ x ∈ U, ∀ k,
    divCovariantDeriv e (Γ.cotangentTensor e) (covariantDeriv e Γ u) x k = covariantDerivAlong e Γ k (divCovariantDeriv e Γ u) x + ∑ l, e.contractedCurvature x k l • covariantDerivAlong e Γ l u x +
      ∑ i, curvature e Γ x i k (covariantDerivAlong e Γ i u x) +
      divergence e (Γ.cotangentTensor e) (fun y => WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => curvature e Γ y i j (u y)) x k

def DivergenceCoordinateFormula : Prop := ∀ {e : Frame} {U : Set RealFourSpace} {w : RealFourSpace → RealFourSpace}, e.IsSmoothOn U → ∀ x ∈ U,
  DifferentiableAt ℝ w x → e.volumeDensity x * divergence e (0 : Connection ℝ) w x =
    ∑ m, fderiv ℝ (fun y => e.volumeDensity y * e y (w y) m) x (EuclideanSpace.single m 1)

def LocalDivergenceTheorem : Prop := ∀ {e : Frame} {U K : Set RealFourSpace} {w : RealFourSpace → RealFourSpace}, e.IsSmoothOn U → IsCompact K →
  K ⊆ U → ContDiffOn ℝ 1 w U → (∀ x ∈ U, x ∉ K → w x = 0) →
  ∫ x in U, divergence e (0 : Connection ℝ) w x * e.volumeDensity x = 0

structure LocalMaxAndSecondDerivInCoordinates : Prop where
  covariantDeriv_eq_zero_and_nonpos_of_isLocalMax : ∀ {e : Frame} {U : Set RealFourSpace} {f : RealFourSpace → ℝ}, e.IsSmoothOn U → ∀ x ∈ U, ContDiffAt ℝ 2 f x →
    IsLocalMax f x → covariantDeriv e (0 : Connection ℝ) f x = 0 ∧ divCovariantDeriv e (0 : Connection ℝ) f x ≤ 0
  traceSecondCovariantDeriv_eq_sum_fderiv : ∀ {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] {e : Frame} {U : Set RealFourSpace}
    {f : RealFourSpace → A}, e.IsSmoothOn U → ∀ x ∈ U, ContDiffAt ℝ 2 f x → divCovariantDeriv e (0 : Connection A) f x =
      ∑ i, (fderiv ℝ (fderiv ℝ f) x (e.basisVector i x) (e.basisVector i x) +
        fderiv ℝ f x (fderiv ℝ (e.basisVector i) x (e.basisVector i x) - ∑ k, e.connectionCoeff i i k x • e.basisVector k x))

end MonopoleEquations
