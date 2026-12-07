import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
import MonopoleEquations.ConnectionsAndCurvature.SelfDualTensorsAndGaugeFields
open scoped ContDiff Topology Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SmoothLocalConvergenceGaugeFields

theorem contDiff_det : ContDiff ℝ ∞ (fun M : RealFourSpace →L[ℝ] RealFourSpace => M.det) := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have : (fun M : RealFourSpace →L[ℝ] RealFourSpace => M.det) = fun M => ∑ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, (EuclideanSpace.proj (σ i) ∘L
        ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i 1)) M := by
    funext M
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
  rw [this]
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ContinuousLinearMap.contDiff _)

theorem isOpen_setOf_isInvertible : IsOpen {M : RealFourSpace →L[ℝ] RealFourSpace | M.IsInvertible} := by
  have : {M : RealFourSpace →L[ℝ] RealFourSpace | M.IsInvertible} = range ((↑) : (RealFourSpace ≃L[ℝ] RealFourSpace) → RealFourSpace →L[ℝ] RealFourSpace) := by
    ext M; rfl
  rw [this]; exact ContinuousLinearEquiv.isOpen

theorem contDiffOn_inv_abs_det : ContDiffOn ℝ ∞ (fun M : RealFourSpace →L[ℝ] RealFourSpace => |M.det|⁻¹) {M | M.det ≠ 0} := by
  intro M hM
  have hM' : M.det ≠ 0 := hM
  have h1 : ContDiffAt ℝ ∞ (fun N : RealFourSpace →L[ℝ] RealFourSpace => |N.det|) M :=
    (contDiffAt_abs (n := ⊤) hM').comp M (contDiff_det.contDiffAt)
  exact (h1.inv (abs_ne_zero.2 hM')).contDiffWithinAt

theorem det_ne_zero_of_isInvertible {M : RealFourSpace →L[ℝ] RealFourSpace} (h : M.IsInvertible) : M.det ≠ 0 := by
  obtain ⟨A, rfl⟩ := h
  exact (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero

variable {ι : Type} {l : Ultrafilter ι} {U : Set RealFourSpace} {e : ι → Frame} {e' : Frame}
  [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem tendstoSmoothLocally_basisVector (he : TendstoSmoothLocally (l : Filter ι) U e e') (i : Fin 4) :
    TendstoSmoothLocally (l : Filter ι) U (fun n => (e n).basisVector i) (e'.basisVector i) :=
  (he.continuousLinearMap (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i 1))).congr_of_forall_eq
    (fun _ _ => by simp [Frame.basisVector]) (fun _ => by simp [Frame.basisVector])

theorem tendstoSmoothLocally_directionalDeriv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (he : TendstoSmoothLocally (l : Filter ι) U e e') (i : Fin 4) {u : ι → RealFourSpace → W} {u' : RealFourSpace → W}
    (hu : TendstoSmoothLocally (l : Filter ι) U u u') :
    TendstoSmoothLocally (l : Filter ι) U (fun n => (e n).directionalDeriv i (u n)) (e'.directionalDeriv i u') :=
  ((tendstoSmoothLocally_fderiv hu).bilinear (ContinuousLinearMap.apply ℝ W).flip (tendstoSmoothLocally_basisVector he i)).congr_of_forall_eq
    (fun _ _ => by simp [Frame.directionalDeriv]) (fun _ => by simp [Frame.directionalDeriv])

theorem tendstoSmoothLocally_coframe (he : TendstoSmoothLocally (l : Filter ι) U e e') (he' : e'.IsSmoothOn U) :
    TendstoSmoothLocally (l : Filter ι) U (fun n => (e n).coframe) e'.coframe :=
  he.comp_contDiffOn isOpen_setOf_isInvertible
    (fun _ hM => (ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse hM).contDiffWithinAt)
    (fun x hx => he'.isInvertible x hx)

theorem tendstoSmoothLocally_volumeDensity (he : TendstoSmoothLocally (l : Filter ι) U e e') (he' : e'.IsSmoothOn U) :
    TendstoSmoothLocally (l : Filter ι) U (fun n => (e n).volumeDensity) e'.volumeDensity :=
  he.comp_contDiffOn (O := {M : RealFourSpace →L[ℝ] RealFourSpace | M.det ≠ 0}) (φ := fun M => |M.det|⁻¹)
    (isOpen_ne_fun ContinuousLinearMap.continuous_det continuous_const) contDiffOn_inv_abs_det
    (fun x hx => show (e' x).det ≠ 0 from det_ne_zero_of_isInvertible (he'.isInvertible x hx))

theorem tendstoSmoothLocally_vectorFieldBracket_basisVector (he : TendstoSmoothLocally (l : Filter ι) U e e') (i j : Fin 4) :
    TendstoSmoothLocally (l : Filter ι) U (fun n => VectorField.lieBracket ℝ ((e n).basisVector i) ((e n).basisVector j))
      (VectorField.lieBracket ℝ (e'.basisVector i) (e'.basisVector j)) :=
  ((tendstoSmoothLocally_directionalDeriv he i (tendstoSmoothLocally_basisVector he j)).sub (tendstoSmoothLocally_directionalDeriv he j (tendstoSmoothLocally_basisVector he i))).congr_of_forall_eq
    (fun _ _ => by rw [VectorField.lieBracket_eq]; rfl) (fun _ => by rw [VectorField.lieBracket_eq]; rfl)

theorem tendstoSmoothLocally_structureCoeff (he : TendstoSmoothLocally (l : Filter ι) U e e') (he' : e'.IsSmoothOn U) (i j k : Fin 4) :
    TendstoSmoothLocally (l : Filter ι) U (fun n => (e n).structureCoeff i j k) (e'.structureCoeff i j k) :=
  (((tendstoSmoothLocally_coframe he he').bilinear (ContinuousLinearMap.apply ℝ RealFourSpace).flip (tendstoSmoothLocally_vectorFieldBracket_basisVector he i j)).continuousLinearMap
    (EuclideanSpace.proj k)).congr_of_forall_eq (fun _ _ => by simp [Frame.structureCoeff]) (fun _ => by simp [Frame.structureCoeff])

theorem tendstoSmoothLocally_connectionCoeff (he : TendstoSmoothLocally (l : Filter ι) U e e') (he' : e'.IsSmoothOn U) (i j k : Fin 4) :
    TendstoSmoothLocally (l : Filter ι) U (fun n => (e n).connectionCoeff i j k) (e'.connectionCoeff i j k) :=
  (((tendstoSmoothLocally_structureCoeff he he' i j k).sub (tendstoSmoothLocally_structureCoeff he he' i k j)).sub (tendstoSmoothLocally_structureCoeff he he' j k i)).comp_contDiffOn
    (φ := fun t : ℝ => t / 2) isOpen_univ (contDiff_id.div_const 2).contDiffOn (mapsTo_univ _ _)

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {Γ : ι → Connection W} {Γ' : Connection W}

theorem tendstoSmoothLocally_covariantDerivAlong (he : TendstoSmoothLocally (l : Filter ι) U e e')
    (hΓ : ∀ i, TendstoSmoothLocally (l : Filter ι) U (fun n x => Γ n x i) (fun x => Γ' x i)) (i : Fin 4)
    {u : ι → RealFourSpace → W} {u' : RealFourSpace → W} (hu : TendstoSmoothLocally (l : Filter ι) U u u') :
    TendstoSmoothLocally (l : Filter ι) U (fun n => covariantDerivAlong (e n) (Γ n) i (u n)) (covariantDerivAlong e' Γ' i u') :=
  ((tendstoSmoothLocally_directionalDeriv he i hu).add ((hΓ i).bilinear (ContinuousLinearMap.apply ℝ W).flip hu)).congr_of_forall_eq
    (fun _ _ => by simp [covariantDerivAlong]) (fun _ => by simp [covariantDerivAlong])

theorem tendstoSmoothLocally_iteratedCovariantDerivAlong (he : TendstoSmoothLocally (l : Filter ι) U e e')
    (hΓ : ∀ i, TendstoSmoothLocally (l : Filter ι) U (fun n x => Γ n x i) (fun x => Γ' x i)) (I : List (Fin 4))
    {u : ι → RealFourSpace → W} {u' : RealFourSpace → W} (hu : TendstoSmoothLocally (l : Filter ι) U u u') :
    TendstoSmoothLocally (l : Filter ι) U (fun n => iteratedCovariantDerivAlong (e n) (Γ n) I (u n)) (iteratedCovariantDerivAlong e' Γ' I u') := by
  induction I with
  | nil => exact hu
  | cons i I ih => exact tendstoSmoothLocally_covariantDerivAlong he hΓ i ih

theorem tendstoSmoothLocally_firstOrderOperator (he : TendstoSmoothLocally (l : Filter ι) U e e')
    (hΓ : ∀ i, TendstoSmoothLocally (l : Filter ι) U (fun n x => Γ n x i) (fun x => Γ' x i))
    (γ : Fin 4 → (W →L[ℝ] W')) {u : ι → RealFourSpace → W} {u' : RealFourSpace → W} (hu : TendstoSmoothLocally (l : Filter ι) U u u') :
    TendstoSmoothLocally (l : Filter ι) U (fun n => covariantFirstOrderOperator (e n) (Γ n) γ (u n)) (covariantFirstOrderOperator e' Γ' γ u') :=
  (TendstoSmoothLocally.sum (f := fun i n x => γ i (covariantDerivAlong (e n) (Γ n) i (u n) x))
    (g := fun i x => γ i (covariantDerivAlong e' Γ' i u' x)) Finset.univ he.isOpen
    (fun i _ => (tendstoSmoothLocally_covariantDerivAlong he hΓ i hu).continuousLinearMap (γ i))).congr_of_forall_eq (fun _ _ => rfl) (fun _ => rfl)

theorem tendstoSmoothLocally_iteratedCovariantDerivNormSq (he : TendstoSmoothLocally (l : Filter ι) U e e')
    (hΓ : ∀ i, TendstoSmoothLocally (l : Filter ι) U (fun n x => Γ n x i) (fun x => Γ' x i)) (k : ℕ)
    {u : ι → RealFourSpace → W} {u' : RealFourSpace → W} (hu : TendstoSmoothLocally (l : Filter ι) U u u') :
    TendstoSmoothLocally (l : Filter ι) U (fun n => iteratedCovariantDerivNormSq (e n) (Γ n) k (u n)) (iteratedCovariantDerivNormSq e' Γ' k u') :=
  (TendstoSmoothLocally.sum (f := fun I n x => ‖iteratedCovariantDerivAlong (e n) (Γ n) (List.ofFn I) (u n) x‖ ^ 2)
    (g := fun I x => ‖iteratedCovariantDerivAlong e' Γ' (List.ofFn I) u' x‖ ^ 2) Finset.univ he.isOpen
    (fun I _ => (tendstoSmoothLocally_iteratedCovariantDerivAlong he hΓ (List.ofFn I) hu).norm_sq)).congr_of_forall_eq (fun _ _ => rfl) (fun _ => rfl)
end

end SmoothLocalConvergenceGaugeFields
end MonopoleEquations
