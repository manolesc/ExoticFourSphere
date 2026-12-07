import MonopoleEquations.ConnectionsAndCurvature.SelfDualTensorsAndGaugeFields
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations

structure CurvatureIdentities : Prop where
  secondCovariantDeriv_sub_swap_eq_curvature : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    {Γ : Connection W} {u : RealFourSpace → W}, e.IsSmoothOn U → ContDiffOn ℝ ∞ Γ U → ContDiffOn ℝ ∞ u U →
    ∀ x ∈ U, ∀ i j, iteratedCovariantDerivTwo e Γ u x i j - iteratedCovariantDerivTwo e Γ u x j i = curvature e Γ x i j (u x)
  curvature_swap : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W) x i j,
    curvature e Γ x j i = -curvature e Γ x i j
  inner_curvature_apply_eq_neg : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    {Γ : Connection W}, e.IsSmoothOn U → Γ.IsMetricOn U → ∀ x ∈ U, ∀ i j v w,
    ⟪curvature e Γ x i j v, w⟫ = -⟪v, curvature e Γ x i j w⟫
  curvature_add : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    {Γ a : Connection W}, e.IsSmoothOn U → ContDiffOn ℝ ∞ Γ U → ContDiffOn ℝ ∞ a U → ∀ x ∈ U, ∀ i j,
    curvature e (Γ + a) x i j = curvature e Γ x i j + curvature e a x i j +
      (Γ x i * a x j - a x j * Γ x i) - (Γ x j * a x i - a x i * Γ x j)

structure CurvatureOfInducedConnections : Prop where
  curvature_cotangentTensor_apply : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    {Γ : Connection W}, e.IsSmoothOn U → ContDiffOn ℝ ∞ Γ U → ∀ x ∈ U, ∀ i j (w : CotangentTensor W) k,
    curvature e (Γ.cotangentTensor e) x i j w k = curvature e Γ x i j (w k) - ∑ l, e.curvatureTensor x i j k l • w l
  curvature_cotangentTensorPow : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
    {Γ : Connection W}, e.IsSmoothOn U → ContDiffOn ℝ ∞ Γ U → ∀ x ∈ U, ∀ i j k (w : CotangentTensorPow k W) I,
    curvature e (Γ.cotangentTensorPow e k) x i j w I = curvature e Γ x i j (w I) -
      ∑ a : Fin k, ∑ m, e.curvatureTensor x i j (I a) m • w (Function.update I a m)
  curvature_orthogonalSum : ∀ {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'}, e.IsSmoothOn U →
    ContDiffOn ℝ ∞ Γ U → ContDiffOn ℝ ∞ Γ' U → ∀ x ∈ U, ∀ i j,
    curvature e (Γ.orthogonalSum Γ') x i j = orthogonalSumProd (curvature e Γ x i j ∘L orthogonalSumFst W W') (curvature e Γ' x i j ∘L orthogonalSumSnd W W')
  curvatureTensor_eq_connectionCoeff : ∀ {e : Frame} {U : Set RealFourSpace}, e.IsSmoothOn U → ∀ x ∈ U, ∀ i j k l, e.curvatureTensor x i j k l =
    e.directionalDeriv i (e.connectionCoeff j k l) x - e.directionalDeriv j (e.connectionCoeff i k l) x +
      ∑ m, (e.connectionCoeff j k m x * e.connectionCoeff i m l x - e.connectionCoeff i k m x * e.connectionCoeff j m l x) -
      ∑ m, e.structureCoeff i j m x * e.connectionCoeff m k l x

structure CurvatureTensorSymmetries : Prop where
  curvatureTensor_antisymm_first_pair : ∀ (e : Frame) x i j k l, e.curvatureTensor x j i k l = -e.curvatureTensor x i j k l
  curvatureTensor_antisymm_last_pair : ∀ {e : Frame} {U : Set RealFourSpace}, e.IsSmoothOn U → ∀ x ∈ U, ∀ i j k l,
    e.curvatureTensor x i j l k = -e.curvatureTensor x i j k l
  curvatureTensor_cyclic_sum_eq_zero : ∀ {e : Frame} {U : Set RealFourSpace}, e.IsSmoothOn U → ∀ x ∈ U, ∀ i j k l,
    e.curvatureTensor x i j k l + e.curvatureTensor x j k i l + e.curvatureTensor x k i j l = 0
  curvatureTensor_pair_symm : ∀ {e : Frame} {U : Set RealFourSpace}, e.IsSmoothOn U → ∀ x ∈ U, ∀ i j k l,
    e.curvatureTensor x i j k l = e.curvatureTensor x k l i j
  contractedCurvature_symm : ∀ {e : Frame} {U : Set RealFourSpace}, e.IsSmoothOn U → ∀ x ∈ U, ∀ j k, e.contractedCurvature x j k = e.contractedCurvature x k j
  curvatureSelfDualBlock_symm : ∀ {e : Frame} {U : Set RealFourSpace}, e.IsSmoothOn U → ∀ x ∈ U, ∀ a b, e.curvatureSelfDualBlock x a b = e.curvatureSelfDualBlock x b a
  curvatureAntiSelfDualBlock_symm : ∀ {e : Frame} {U : Set RealFourSpace}, e.IsSmoothOn U → ∀ x ∈ U, ∀ a b, e.curvatureAntiSelfDualBlock x a b = e.curvatureAntiSelfDualBlock x b a
  sum_curvatureSelfDualBlock_diag : ∀ {e : Frame} {U : Set RealFourSpace}, e.IsSmoothOn U → ∀ x ∈ U, ∑ a, e.curvatureSelfDualBlock x a a = -e.scalarCurvature x / 2
  trace_curvatureAntiSelfDualBlock : ∀ {e : Frame} {U : Set RealFourSpace}, e.IsSmoothOn U → ∀ x ∈ U, ∑ a, e.curvatureAntiSelfDualBlock x a a = -e.scalarCurvature x / 2

structure ParallelMapProperties : Prop where
  covariantDerivAlong_map_eq : ∀ {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'}
    {κ : RealFourSpace → (W →L[ℝ] W')} {u : RealFourSpace → W}, IsOpen U → IsParallel e U Γ Γ' κ → ∀ x ∈ U,
    DifferentiableAt ℝ u x → ∀ i, covariantDerivAlong e Γ' i (fun y => κ y (u y)) x = κ x (covariantDerivAlong e Γ i u x)
  isParallel_cotangentTensorMap : ∀ {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'}
    {κ : RealFourSpace → (W →L[ℝ] W')}, IsOpen U → IsParallel e U Γ Γ' κ →
    IsParallel e U (Γ.cotangentTensor e) (Γ'.cotangentTensor e) (fun x => pullbackTensorMap 1 (κ x)) ∧
      ∀ k, IsParallel e U (Γ.cotangentTensorPow e k) (Γ'.cotangentTensorPow e k) fun x => iteratedTensorMap k 1 (κ x)
  iteratedCovariantDeriv_map_eq : ∀ {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'}
    {κ : RealFourSpace → (W →L[ℝ] W')} {u : RealFourSpace → W}, e.IsSmoothOn U → ContDiffOn ℝ ∞ Γ U →
    IsParallel e U Γ Γ' κ → ContDiffOn ℝ ∞ u U → ∀ x ∈ U, ∀ k,
    (∀ I, iteratedCovariantDerivTensor e Γ' k (fun y => κ y (u y)) x I = κ x (iteratedCovariantDerivTensor e Γ k u x I)) ∧
      ‖iteratedCovariantDerivTensor e Γ' k (fun y => κ y (u y)) x‖ ≤ ‖κ x‖ * ‖iteratedCovariantDerivTensor e Γ k u x‖
  curvature_comp_eq_comp_curvature : ∀ {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'}
    {κ : RealFourSpace → (W →L[ℝ] W')}, e.IsSmoothOn U → ContDiffOn ℝ ∞ Γ U → ContDiffOn ℝ ∞ Γ' U →
    IsParallel e U Γ Γ' κ → ∀ x ∈ U, ∀ i j, curvature e Γ' x i j ∘L κ x = κ x ∘L curvature e Γ x i j
  isParallel_comp : ∀ {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] {e : Frame}
    {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'} {Γ'' : Connection W''} {κ : RealFourSpace → (W →L[ℝ] W')}
    {κ' : RealFourSpace → (W' →L[ℝ] W'')}, IsOpen U → IsParallel e U Γ Γ' κ → IsParallel e U Γ' Γ'' κ' →
    IsParallel e U Γ Γ'' fun x => κ' x ∘L κ x
  isParallel_adjoint : ∀ {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'}
    {κ : RealFourSpace → (W →L[ℝ] W')} {κs : RealFourSpace → (W' →L[ℝ] W)}, IsOpen U → Γ.IsMetricOn U → Γ'.IsMetricOn U →
    IsParallel e U Γ Γ' κ → ContDiffOn ℝ ∞ κs U → (∀ x ∈ U, ∀ v w, ⟪κ x v, w⟫ = ⟪v, κs x w⟫) →
    IsParallel e U Γ' Γ κs
  isParallel_orthogonalSum_maps : ∀ {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (e : Frame) (U : Set RealFourSpace) (Γ : Connection W) (Γ' : Connection W'),
    IsParallel e U (Γ.orthogonalSum Γ') Γ (fun _ => orthogonalSumFst W W') ∧ IsParallel e U (Γ.orthogonalSum Γ') Γ' (fun _ => orthogonalSumSnd W W') ∧
    IsParallel e U Γ (Γ.orthogonalSum Γ') (fun _ => orthogonalSumProd 1 0) ∧ IsParallel e U Γ' (Γ.orthogonalSum Γ') fun _ => orthogonalSumProd 0 1
  isParallel_trace_transpose_antisymmetrize : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (U : Set RealFourSpace)
    (Γ : Connection W), IsParallel e U ((Γ.cotangentTensor e).cotangentTensor e) Γ (fun _ => ∑ i, cotangentTensorEntry W i i) ∧
    IsParallel e U ((Γ.cotangentTensor e).cotangentTensor e) ((Γ.cotangentTensor e).cotangentTensor e) (fun _ => piLpCLM fun i => piLpCLM fun j => cotangentTensorEntry W j i) ∧
    IsParallel e U ((Γ.cotangentTensor e).cotangentTensor e) ((Γ.cotangentTensor e).cotangentTensor e) fun _ => antisymmetrize W

structure LocalIsometryNaturality : Prop where
  contDiffOn_frameChange : ∀ {e e' : Frame} {U U' : Set RealFourSpace} {ψ O}, e.IsLocalIsometry U e' U' ψ O → ContDiffOn ℝ ∞ O U
  directionalDeriv_comp : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {e e' : Frame} {U U' : Set RealFourSpace} {ψ O}
    {f : RealFourSpace → A}, e.IsLocalIsometry U e' U' ψ O → ∀ x ∈ U, DifferentiableAt ℝ f (ψ x) → ∀ i,
    e.directionalDeriv i (fun y => f (ψ y)) x = ∑ j, O x (EuclideanSpace.single i 1) j • e'.directionalDeriv j f (ψ x)
  isParallel_pullback_torsionFreeMetricConnection : ∀ {e e' : Frame} {U U' : Set RealFourSpace} {ψ O}, e.IsLocalIsometry U e' U' ψ O →
    IsParallel e U e.torsionFreeMetricConnection (e'.torsionFreeMetricConnection.pullback ψ O) O
  volumeDensity_eq : ∀ {e e' : Frame} {U U' : Set RealFourSpace} {ψ O}, e.IsLocalIsometry U e' U' ψ O → ∀ x ∈ U,
    e.volumeDensity x = |(fderiv ℝ ψ x).det| * e'.volumeDensity (ψ x)
  isMetricOn_pullback : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e e' : Frame}
    {U U' : Set RealFourSpace} {ψ O} {Γ' : Connection W}, e.IsLocalIsometry U e' U' ψ O →
    (ContDiffOn ℝ ∞ Γ' U' → ContDiffOn ℝ ∞ (Γ'.pullback ψ O) U) ∧
      (Γ'.IsMetricOn U' → (Γ'.pullback ψ O).IsMetricOn U)
  norm_cotangentTensorMap : ∀ {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {O : RealFourSpace →L[ℝ] RealFourSpace} {κ : W →L[ℝ] W'}, (∀ v, ‖O v‖ = ‖v‖) →
    (∀ v, ‖κ v‖ = ‖v‖) → (∀ w, ‖pullbackTensorMap O κ w‖ = ‖w‖) ∧ ∀ k w, ‖iteratedTensorMap k O κ w‖ = ‖w‖
  cotangentTensorMap_comp : ∀ {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']
    (O O' : RealFourSpace →L[ℝ] RealFourSpace) (κ : W' →L[ℝ] W'') (κ' : W →L[ℝ] W'),
    pullbackTensorMap O κ ∘L pullbackTensorMap O' κ' = pullbackTensorMap (O' ∘L O) (κ ∘L κ') ∧
      ∀ k, iteratedTensorMap k O κ ∘L iteratedTensorMap k O' κ' = iteratedTensorMap k (O' ∘L O) (κ ∘L κ')
  isLocalIsometry_comp : ∀ {e e' e'' : Frame} {U U' U'' : Set RealFourSpace} {ψ ψ' O O'}, e.IsLocalIsometry U e' U' ψ O →
    e'.IsLocalIsometry U' e'' U'' ψ' O' → e.IsLocalIsometry U e'' U'' (ψ' ∘ ψ) fun x => O' (ψ x) ∘L O x

structure NaturalUnderLocalIsometry : Prop where
  isParallel_cotangentTensorMap : ∀ {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {e e' : Frame} {U U' : Set RealFourSpace} {ψ O} {Γ : Connection W} {Γ' : Connection W'}
    {κ : RealFourSpace → (W' →L[ℝ] W)}, e.IsLocalIsometry U e' U' ψ O → IsParallel e U (Γ'.pullback ψ O) Γ κ →
    IsParallel e U ((Γ'.cotangentTensor e').pullback ψ O) (Γ.cotangentTensor e) (fun x => pullbackTensorMap (O x) (κ x)) ∧
      ∀ k, IsParallel e U ((Γ'.cotangentTensorPow e' k).pullback ψ O) (Γ.cotangentTensorPow e k) fun x => iteratedTensorMap k (O x) (κ x)
  covariantDeriv_eq_of_isParallel : ∀ {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {e e' : Frame} {U U' : Set RealFourSpace} {ψ O} {Γ : Connection W} {Γ' : Connection W'}
    {κ : RealFourSpace → (W' →L[ℝ] W)} {u : RealFourSpace → W} {u' : RealFourSpace → W'}, e.IsLocalIsometry U e' U' ψ O →
    IsParallel e U (Γ'.pullback ψ O) Γ κ → ContDiffOn ℝ ∞ Γ' U' → ContDiffOn ℝ ∞ u' U' →
    (∀ x ∈ U, u x = κ x (u' (ψ x))) → ∀ x ∈ U,
    covariantDeriv e Γ u x = pullbackTensorMap (O x) (κ x) (covariantDeriv e' Γ' u' (ψ x)) ∧
    (∀ k, iteratedCovariantDerivTensor e Γ k u x = iteratedTensorMap k (O x) (κ x) (iteratedCovariantDerivTensor e' Γ' k u' (ψ x))) ∧
    divCovariantDeriv e Γ u x = κ x (divCovariantDeriv e' Γ' u' (ψ x))
  divergence_eq_of_isParallel : ∀ {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] {e e' : Frame} {U U' : Set RealFourSpace} {ψ O} {Γ : Connection W} {Γ' : Connection W'}
    {κ : RealFourSpace → (W' →L[ℝ] W)} {w : RealFourSpace → CotangentTensor W} {w' : RealFourSpace → CotangentTensor W'}, e.IsLocalIsometry U e' U' ψ O →
    IsParallel e U (Γ'.pullback ψ O) Γ κ → ContDiffOn ℝ ∞ w' U' →
    (∀ x ∈ U, w x = pullbackTensorMap (O x) (κ x) (w' (ψ x))) → ∀ x ∈ U,
    divergence e Γ w x = κ x (divergence e' Γ' w' (ψ x))
  curvature_pullback : ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e e' : Frame}
    {U U' : Set RealFourSpace} {ψ O} {Γ' : Connection W}, e.IsLocalIsometry U e' U' ψ O → ContDiffOn ℝ ∞ Γ' U' → ∀ x ∈ U, ∀ i j,
    curvature e (Γ'.pullback ψ O) x i j = ∑ k, ∑ l, (O x (EuclideanSpace.single i 1) k *
      O x (EuclideanSpace.single j 1) l) • curvature e' Γ' (ψ x) k l
  curvatureAsTensor_eq_and_scalarCurvature_eq : ∀ {e e' : Frame} {U U' : Set RealFourSpace} {ψ O}, e.IsLocalIsometry U e' U' ψ O → ∀ x ∈ U,
    e.curvatureAsTensor x = pullbackTensorMap (O x) (pullbackTensorMap (O x) (pullbackTensorMap (O x) (pullbackTensorMap (O x) 1))) (e'.curvatureAsTensor (ψ x)) ∧
      e.scalarCurvature x = e'.scalarCurvature (ψ x)

end MonopoleEquations
