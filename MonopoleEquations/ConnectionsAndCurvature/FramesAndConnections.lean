import Mathlib
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations

abbrev RealFourSpace := EuclideanSpace ℝ (Fin 4)
abbrev CotangentTensor (W : Type) := PiLp 2 (fun _ : Fin 4 => W)
abbrev CotangentTensorPow (k : ℕ) (W : Type) := PiLp 2 (fun _ : Fin k → Fin 4 => W)
abbrev SelfDualTensor (W : Type) := PiLp 2 (fun _ : Fin 3 => W)

abbrev Frame := RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)
abbrev Connection (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] := RealFourSpace → Fin 4 → (W →L[ℝ] W)

section
variable {A W W' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

def piLpCLM {ι : Type} [Fintype ι] (f : ι → (A →L[ℝ] W)) : A →L[ℝ] PiLp 2 (fun _ : ι => W) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => W)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi f
def piLpProj {ι : Type} [Fintype ι] (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] (j : ι) :
    PiLp 2 (fun _ : ι => W) →L[ℝ] W := PiLp.proj 2 (fun _ : ι => W) j
@[simp] theorem piLpCLM_apply {ι : Type} [Fintype ι] (f : ι → (A →L[ℝ] W)) (a : A) (j : ι) :
    piLpCLM f a j = f j a := rfl
@[simp] theorem piLpProj_apply {ι : Type} [Fintype ι] (j : ι) (w : PiLp 2 (fun _ : ι => W)) :
    piLpProj W j w = w j := rfl

namespace Frame
def basisVector (e : Frame) (i : Fin 4) (x : RealFourSpace) : RealFourSpace := e x (EuclideanSpace.single i 1)
def directionalDeriv (e : Frame) (i : Fin 4) (f : RealFourSpace → A) (x : RealFourSpace) : A := fderiv ℝ f x (e.basisVector i x)
def coframe (e : Frame) (x : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace := (e x).inverse
def structureCoeff (e : Frame) (i j k : Fin 4) (x : RealFourSpace) : ℝ :=
  e.coframe x (VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) x) k
def connectionCoeff (e : Frame) (i j k : Fin 4) (x : RealFourSpace) : ℝ := (e.structureCoeff i j k x - e.structureCoeff i k j x - e.structureCoeff j k i x) / 2
def volumeDensity (e : Frame) (x : RealFourSpace) : ℝ := |(e x).det|⁻¹
structure IsSmoothOn (e : Frame) (U : Set RealFourSpace) : Prop where
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ ∞ e U
  isInvertible : ∀ x ∈ U, (e x).IsInvertible
def flat : Frame := fun _ => ContinuousLinearMap.id ℝ RealFourSpace
end Frame

namespace Connection
structure IsMetricOn (Γ : Connection W) (U : Set RealFourSpace) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ Γ U
  inner_apply_eq_neg : ∀ x ∈ U, ∀ i v w, ⟪Γ x i v, w⟫ = -⟪v, Γ x i w⟫
def cotangentTensor (Γ : Connection W) (e : Frame) : Connection (CotangentTensor W) := fun x i =>
  piLpCLM fun j => Γ x i ∘L piLpProj W j - ∑ k, e.connectionCoeff i j k x • piLpProj W k
def cotangentTensorPow (Γ : Connection W) (e : Frame) (k : ℕ) : Connection (CotangentTensorPow k W) := fun x i =>
  piLpCLM fun I => Γ x i ∘L piLpProj W I -
    ∑ a : Fin k, ∑ m, e.connectionCoeff i (I a) m x • piLpProj W (Function.update I a m)
end Connection

def covariantDerivAlong (e : Frame) (Γ : Connection W) (i : Fin 4) (u : RealFourSpace → W) (x : RealFourSpace) : W :=
  e.directionalDeriv i u x + Γ x i (u x)
def covariantDeriv (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) : CotangentTensor W :=
  WithLp.toLp 2 fun i => covariantDerivAlong e Γ i u x
def iteratedCovariantDerivTwo (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) : RealFourSpace → CotangentTensor (CotangentTensor W) := covariantDeriv e (Γ.cotangentTensor e) (covariantDeriv e Γ u)
noncomputable def iteratedCovariantDerivTensor (e : Frame) (Γ : Connection W) : (k : ℕ) → (RealFourSpace → W) → RealFourSpace → CotangentTensorPow k W
  | 0, u => fun x => WithLp.toLp 2 fun _ => u x
  | k + 1, u => fun x => WithLp.toLp 2 fun I =>
      covariantDerivAlong e (Γ.cotangentTensorPow e k) (I 0) (iteratedCovariantDerivTensor e Γ k u) x (Fin.tail I)
def curvature (e : Frame) (Γ : Connection W) (x : RealFourSpace) (i j : Fin 4) : W →L[ℝ] W :=
  e.directionalDeriv i (fun y => Γ y j) x - e.directionalDeriv j (fun y => Γ y i) x + (Γ x i * Γ x j - Γ x j * Γ x i) -
    ∑ k, e.structureCoeff i j k x • Γ x k
def divergence (e : Frame) (Γ : Connection W) (w : RealFourSpace → CotangentTensor W) (x : RealFourSpace) : W := ∑ i, covariantDeriv e (Γ.cotangentTensor e) w x i i
def divCovariantDeriv (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) : RealFourSpace → W := divergence e Γ (covariantDeriv e Γ u)
def covariantFirstOrderOperator (e : Frame) (Γ : Connection W) (γ : Fin 4 → (W →L[ℝ] W')) (u : RealFourSpace → W) (x : RealFourSpace) : W' :=
  ∑ i, γ i (covariantDerivAlong e Γ i u x)
def principalSymbol (γ : Fin 4 → (W →L[ℝ] W')) : CotangentTensor W →L[ℝ] W' := ∑ i, γ i ∘L piLpProj W i
structure IsParallel (e : Frame) (U : Set RealFourSpace) (Γ : Connection W) (Γ' : Connection W')
    (κ : RealFourSpace → (W →L[ℝ] W')) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ κ U
  frameDeriv_add_comp_eq_comp : ∀ x ∈ U, ∀ i, e.directionalDeriv i κ x + Γ' x i ∘L κ x = κ x ∘L Γ x i
structure HasParallelAnticommutingSymbol (e : Frame) (U : Set RealFourSpace) (Γ : Connection W) (Γ' : Connection W')
    (γ : Fin 4 → (W →L[ℝ] W')) (γs : Fin 4 → (W' →L[ℝ] W)) : Prop where
  inner_apply_eq_inner_adjoint : ∀ i v w, ⟪γ i v, w⟫ = ⟪v, γs i w⟫
  adjoint_comp_add_adjoint_comp : ∀ i j v, γs i (γ j v) + γs j (γ i v) = if i = j then (2 : ℝ) • v else 0
  comp_adjoint_add_comp_adjoint : ∀ i j w, γ i (γs j w) + γ j (γs i w) = if i = j then (2 : ℝ) • w else 0
  symbol_isParallel : IsParallel e U (Γ.cotangentTensor e) Γ' fun _ => principalSymbol γ

namespace Frame
def torsionFreeMetricConnection (e : Frame) : Connection RealFourSpace := Connection.cotangentTensor (0 : Connection ℝ) e
def curvatureTensor (e : Frame) (x : RealFourSpace) (i j k l : Fin 4) : ℝ :=
  curvature e e.torsionFreeMetricConnection x i j (EuclideanSpace.single k 1) l
def contractedCurvature (e : Frame) (x : RealFourSpace) (j k : Fin 4) : ℝ := ∑ i, e.curvatureTensor x i j k i
def scalarCurvature (e : Frame) (x : RealFourSpace) : ℝ := ∑ j, e.contractedCurvature x j j
structure IsLocalIsometry (e : Frame) (U : Set RealFourSpace) (e' : Frame) (U' : Set RealFourSpace) (ψ : RealFourSpace → RealFourSpace)
    (O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) : Prop where
  source_smoothOn : e.IsSmoothOn U
  target_smoothOn : e'.IsSmoothOn U'
  contDiffOn : ContDiffOn ℝ ∞ ψ U
  mapsTo : Set.MapsTo ψ U U'
  norm_frameChange_apply : ∀ x ∈ U, ∀ v, ‖O x v‖ = ‖v‖
  fderiv_comp_frame_eq : ∀ x ∈ U, fderiv ℝ ψ x ∘L e x = e' (ψ x) ∘L O x
end Frame

namespace Connection
def pullback (Γ' : Connection W) (ψ : RealFourSpace → RealFourSpace) (O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) : Connection W := fun x i =>
  ∑ j, O x (EuclideanSpace.single i 1) j • Γ' (ψ x) j
end Connection
def pullbackTensorMap (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') : CotangentTensor W →L[ℝ] CotangentTensor W' :=
  piLpCLM fun i => ∑ j, O (EuclideanSpace.single i 1) j • (κ ∘L piLpProj W j)
def iteratedTensorMap (k : ℕ) (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') : CotangentTensorPow k W →L[ℝ] CotangentTensorPow k W' :=
  piLpCLM fun I => ∑ J : Fin k → Fin 4,
    (∏ a, O (EuclideanSpace.single (I a) 1) (J a)) • (κ ∘L piLpProj W J)
end

end MonopoleEquations
