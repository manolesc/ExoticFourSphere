import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeApply
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {e : Frame} {U U' : Set RealFourSpace} {x : RealFourSpace}
  {Γ : Connection W} {Γ' : Connection W'} {u v : RealFourSpace → W}

namespace QuaternionicConnectionTensor
theorem imCoords_eq_inner (p : ℍ) (a : Fin 3) : imCoords p a = ⟪imaginaryUnits a, p⟫ := by
  rw [Quaternion.inner_def]; fin_cases a <;> simp [imCoords, imaginaryUnits, Quaternion.re_mul]

theorem imCoords_commutator_antisymm (p : ℍ) (a b : Fin 3) :
    imCoords (p * imaginaryUnits b - imaginaryUnits b * p) a = -imCoords (p * imaginaryUnits a - imaginaryUnits a * p) b := by
  fin_cases a <;> fin_cases b <;> simp only [imCoords, imaginaryUnits] <;>
    simp [Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem imaginaryTensor_apply (Γ : Connection W) (sp : RealFourSpace → Fin 4 → ℍ) (x : RealFourSpace) (i : Fin 4) (w : SelfDualTensor W) (a : Fin 3) :
    Γ.imaginaryTensor sp x i w a = Γ x i (w a) + ∑ b, imCoords (sp x i * imaginaryUnits b - imaginaryUnits b * sp x i) a • w b := by
  simp [Connection.imaginaryTensor]

theorem orthogonalSumProd_eq_add_comp {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : A →L[ℝ] W)
    (g : A →L[ℝ] W') : orthogonalSumProd f g = orthogonalSumProd (ContinuousLinearMap.id ℝ W) 0 ∘L f +
      orthogonalSumProd 0 (ContinuousLinearMap.id ℝ W') ∘L g := by
  ext a : 1
  apply WithLp.ofLp_injective
  ext <;> simp [orthogonalSumProd]
theorem orthogonalSumProd_ofLp_fst {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : A →L[ℝ] W)
    (g : A →L[ℝ] W') (a : A) : (orthogonalSumProd f g a).ofLp.1 = f a := rfl
theorem orthogonalSumProd_ofLp_snd {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : A →L[ℝ] W)
    (g : A →L[ℝ] W') (a : A) : (orthogonalSumProd f g a).ofLp.2 = g a := rfl
end QuaternionicConnectionTensor
open QuaternionicConnectionTensor

theorem contDiffOn_coeff (hΓ : ContDiffOn ℝ ∞ Γ U) (i : Fin 4) : ContDiffOn ℝ ∞ (fun x => Γ x i) U :=
  contDiffOn_pi.1 hΓ i
theorem contDiffOn_cotangentTensor (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) : ContDiffOn ℝ ∞ (Γ.cotangentTensor e) U := by
  refine contDiffOn_pi.2 fun i => ?_
  unfold Connection.cotangentTensor
  exact contDiffOn_piLpCLM fun j => ((contDiffOn_coeff hΓ i).clm_comp contDiffOn_const).sub
    (ContDiffOn.sum fun k _ => (he.contDiffOn_connectionCoeff i j k).smul contDiffOn_const)
theorem contDiffOn_cotangentTensorPow (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (k : ℕ) :
    ContDiffOn ℝ ∞ (Γ.cotangentTensorPow e k) U := by
  refine contDiffOn_pi.2 fun i => ?_
  unfold Connection.cotangentTensorPow
  exact contDiffOn_piLpCLM fun I => ((contDiffOn_coeff hΓ i).clm_comp contDiffOn_const).sub
    (ContDiffOn.sum fun a _ => ContDiffOn.sum fun m _ => (he.contDiffOn_connectionCoeff i (I a) m).smul contDiffOn_const)
theorem Connection.IsMetricOn.mono (h : Γ.IsMetricOn U) (hs : U' ⊆ U) : Γ.IsMetricOn U' :=
  ⟨h.contDiffOn.mono hs, fun x hx => h.inner_apply_eq_neg x (hs hx)⟩
theorem Connection.isMetricOn_zero : (0 : Connection W).IsMetricOn U :=
  ⟨contDiffOn_const, fun x _ i v w => by simp⟩
theorem Connection.IsMetricOn.cotangentTensor (h : Γ.IsMetricOn U) (he : e.IsSmoothOn U) : (Γ.cotangentTensor e).IsMetricOn U := by
  refine ⟨contDiffOn_cotangentTensor he h.contDiffOn, fun x hx i v w => ?_⟩
  have key : ∑ j, ∑ k, e.connectionCoeff i j k x * ⟪v k, w j⟫ = -∑ j, ∑ k, e.connectionCoeff i j k x * ⟪v j, w k⟫ := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [e.connectionCoeff_swap_right i j k x]; ring
  simp only [PiLp.inner_apply, Connection.cotangentTensor_apply, inner_sub_left, inner_sub_right, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, h.inner_apply_eq_neg x hx, Finset.sum_sub_distrib]
  rw [key]; simp only [Finset.sum_neg_distrib]; ring
theorem Connection.IsMetricOn.cotangentTensorPow (h : Γ.IsMetricOn U) (he : e.IsSmoothOn U) (k : ℕ) :
    (Γ.cotangentTensorPow e k).IsMetricOn U := by
  refine ⟨contDiffOn_cotangentTensorPow he h.contDiffOn k, fun x hx i v w => ?_⟩
  have key : ∀ a : Fin k, ∑ I : Fin k → Fin 4, ∑ m, e.connectionCoeff i (I a) m x *
      ⟪v (Function.update I a m), w I⟫ =
      -∑ I : Fin k → Fin 4, ∑ m, e.connectionCoeff i (I a) m x * ⟪v I, w (Function.update I a m)⟫ := by
    intro a
    let σ : (Fin k → Fin 4) × Fin 4 → (Fin k → Fin 4) × Fin 4 :=
      fun p => (Function.update p.1 a p.2, p.1 a)
    have hσ : Function.Involutive σ := by
      rintro ⟨I, m⟩; simp [σ]
    rw [← Finset.sum_neg_distrib]
    simp_rw [← Finset.sum_neg_distrib]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv hσ.toPerm _ _ fun p => ?_
    obtain ⟨I, m⟩ := p
    simp only [Function.Involutive.coe_toPerm, σ, Function.update_self, Function.update_idem,
      Function.update_eq_self]
    rw [e.connectionCoeff_swap_right i m (I a) x]; ring
  simp only [PiLp.inner_apply, Connection.cotangentTensorPow_apply, inner_sub_left, inner_sub_right, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, h.inner_apply_eq_neg x hx, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun I a => ∑ m, e.connectionCoeff i (I a) m x * ⟪v (Function.update I a m), w I⟫),
    Finset.sum_comm (f := fun I a => ∑ m, e.connectionCoeff i (I a) m x * ⟪v I, w (Function.update I a m)⟫)]
  simp only [key, Finset.sum_neg_distrib]; ring
theorem Connection.IsMetricOn.orthogonalSum (h : Γ.IsMetricOn U) (h' : Γ'.IsMetricOn U) : (Γ.orthogonalSum Γ').IsMetricOn U := by
  refine ⟨contDiffOn_pi.2 fun i => ?_, fun x hx i v w => ?_⟩
  · have hf : (fun x => Γ.orthogonalSum Γ' x i) = fun x =>
        orthogonalSumProd (ContinuousLinearMap.id ℝ W) 0 ∘L (Γ x i ∘L orthogonalSumFst W W') +
        orthogonalSumProd 0 (ContinuousLinearMap.id ℝ W') ∘L (Γ' x i ∘L orthogonalSumSnd W W') :=
      funext fun x => orthogonalSumProd_eq_add_comp _ _
    rw [hf]
    exact (contDiffOn_const.clm_comp ((contDiffOn_coeff h.contDiffOn i).clm_comp contDiffOn_const)).add
      (contDiffOn_const.clm_comp ((contDiffOn_coeff h'.contDiffOn i).clm_comp contDiffOn_const))
  · simp only [Connection.orthogonalSum, WithLp.prod_inner_apply, orthogonalSumProd_ofLp_fst, orthogonalSumProd_ofLp_snd, ContinuousLinearMap.comp_apply,
      orthogonalSumFst_apply, orthogonalSumSnd_apply, h.inner_apply_eq_neg x hx, h'.inner_apply_eq_neg x hx]
    rw [neg_add]; rfl
namespace QuaternionicConnectionTensor
theorem IsMetricOn.imaginaryTensor (h : Γ.IsMetricOn U) {sp : RealFourSpace → Fin 4 → ℍ} (hsp : ContDiffOn ℝ ∞ sp U) :
    (Γ.imaginaryTensor sp).IsMetricOn U := by
  refine ⟨contDiffOn_pi.2 fun i => ?_, fun x hx i v w => ?_⟩
  · unfold Connection.imaginaryTensor
    have hs : ContDiffOn ℝ ∞ (fun x => sp x i) U := contDiffOn_pi.1 hsp i
    have hq : ∀ a b, ContDiffOn ℝ ∞ (fun x => imCoords (sp x i * imaginaryUnits b - imaginaryUnits b * sp x i) a) U := by
      intro a b
      simp_rw [imCoords_eq_inner]
      exact contDiffOn_const.inner ℝ ((hs.mul contDiffOn_const).sub (contDiffOn_const.mul hs))
    exact contDiffOn_piLpCLM fun a => ((contDiffOn_coeff h.contDiffOn i).clm_comp contDiffOn_const).add
      (ContDiffOn.sum fun b _ => (hq a b).smul contDiffOn_const)
  · have key : ∑ a, ∑ b, imCoords (sp x i * imaginaryUnits b - imaginaryUnits b * sp x i) a * ⟪v b, w a⟫ =
        -∑ a, ∑ b, imCoords (sp x i * imaginaryUnits b - imaginaryUnits b * sp x i) a * ⟪v a, w b⟫ := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [imCoords_commutator_antisymm (sp x i) b a]; ring
    simp only [PiLp.inner_apply, imaginaryTensor_apply, inner_add_left, inner_add_right, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, h.inner_apply_eq_neg x hx, Finset.sum_add_distrib]
    rw [key]; simp only [Finset.sum_neg_distrib]; ring
end QuaternionicConnectionTensor
theorem Frame.IsSmoothOn.contDiffOn_selfDualConnectionForm (he : e.IsSmoothOn U) : ContDiffOn ℝ ∞ e.selfDualConnectionForm U :=
  contDiffOn_pi.2 fun i => ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
    ((he.contDiffOn_connectionCoeff i j k).div_const 4).smul contDiffOn_const
theorem Frame.IsSmoothOn.contDiffOn_antiSelfDualConnectionForm (he : e.IsSmoothOn U) : ContDiffOn ℝ ∞ e.antiSelfDualConnectionForm U :=
  contDiffOn_pi.2 fun i => (ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
    ((he.contDiffOn_connectionCoeff i j k).div_const 4).smul contDiffOn_const).neg
theorem Connection.IsMetricOn.selfDualTensor (h : Γ.IsMetricOn U) (he : e.IsSmoothOn U) : (Γ.selfDualTensor e).IsMetricOn U :=
  QuaternionicConnectionTensor.IsMetricOn.imaginaryTensor h he.contDiffOn_selfDualConnectionForm
theorem Connection.IsMetricOn.antiSelfDualTensor (h : Γ.IsMetricOn U) (he : e.IsSmoothOn U) : (Γ.antiSelfDualTensor e).IsMetricOn U :=
  QuaternionicConnectionTensor.IsMetricOn.imaginaryTensor h he.contDiffOn_antiSelfDualConnectionForm
theorem Frame.IsSmoothOn.isMetricOn_torsionFreeMetricConnection (he : e.IsSmoothOn U) : e.torsionFreeMetricConnection.IsMetricOn U :=
  Connection.isMetricOn_zero.cotangentTensor he
theorem Frame.star_selfDualConnectionForm (e : Frame) (x : RealFourSpace) (i : Fin 4) : star (e.selfDualConnectionForm x i) = -e.selfDualConnectionForm x i := by
  have hs : ∀ (r : ℝ) (q : ℍ), star (r • q) = r • star q := fun r q => by ext <;> simp
  unfold Frame.selfDualConnectionForm
  simp only [star_sum, hs, star_mul, star_star]
  conv_lhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [e.connectionCoeff_swap_right i j k x]; simp [neg_div]
theorem Frame.star_antiSelfDualConnectionForm (e : Frame) (x : RealFourSpace) (i : Fin 4) : star (e.antiSelfDualConnectionForm x i) = -e.antiSelfDualConnectionForm x i := by
  have hs : ∀ (r : ℝ) (q : ℍ), star (r • q) = r • star q := fun r q => by ext <;> simp
  unfold Frame.antiSelfDualConnectionForm
  simp only [star_neg, star_sum, hs, star_mul, star_star, neg_neg]
  conv_lhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [e.connectionCoeff_swap_right i j k x]; simp [neg_div]
theorem contDiffOn_covariantDerivAlong_of_frame (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hu : ContDiffOn ℝ ∞ u U)
    (i : Fin 4) : ContDiffOn ℝ ∞ (covariantDerivAlong e Γ i u) U :=
  (he.contDiffOn_directionalDeriv hu i).add ((contDiffOn_coeff hΓ i).clm_apply hu)
theorem contDiffOn_covariantDeriv (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (covariantDeriv e Γ u) U :=
  contDiffOn_toLp fun i => contDiffOn_covariantDerivAlong_of_frame he hΓ hu i
theorem contDiffOn_secondCovariantDeriv (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (iteratedCovariantDerivTwo e Γ u) U :=
  contDiffOn_covariantDeriv he (contDiffOn_cotangentTensor he hΓ) (contDiffOn_covariantDeriv he hΓ hu)
theorem contDiffOn_iteratedCovariantDeriv (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hu : ContDiffOn ℝ ∞ u U)
    (k : ℕ) : ContDiffOn ℝ ∞ (iteratedCovariantDerivTensor e Γ k u) U := by
  induction k with
  | zero => exact contDiffOn_piLp_iff.2 fun I => by simpa using hu
  | succ k ih =>
    refine contDiffOn_piLp_iff.2 fun I => ?_
    simp only [iteratedCovariantDeriv_succ_apply]
    exact contDiffOn_piLp_iff.1 (contDiffOn_covariantDerivAlong_of_frame he (contDiffOn_cotangentTensorPow he hΓ k) ih (I 0)) (Fin.tail I)
theorem contDiffOn_divergence (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) {w : RealFourSpace → CotangentTensor W}
    (hw : ContDiffOn ℝ ∞ w U) : ContDiffOn ℝ ∞ (divergence e Γ w) U := by
  unfold divergence
  exact ContDiffOn.sum fun i _ =>
    contDiffOn_piLp_iff.1 (contDiffOn_piLp_iff.1 (contDiffOn_covariantDeriv he (contDiffOn_cotangentTensor he hΓ) hw) i) i
theorem contDiffOn_traceSecondCovariantDeriv (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (divCovariantDeriv e Γ u) U :=
  contDiffOn_divergence he hΓ (contDiffOn_covariantDeriv he hΓ hu)
theorem contDiffOn_firstOrderOperator_of_frame (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hu : ContDiffOn ℝ ∞ u U)
    (γ : Fin 4 → (W →L[ℝ] W')) : ContDiffOn ℝ ∞ (covariantFirstOrderOperator e Γ γ u) U := by
  unfold covariantFirstOrderOperator
  exact ContDiffOn.sum fun i _ => (γ i).contDiff.comp_contDiffOn (contDiffOn_covariantDerivAlong_of_frame he hΓ hu i)
theorem contDiffOn_curvature (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => curvature e Γ x i j) U := by
  unfold curvature
  exact (((he.contDiffOn_directionalDeriv (contDiffOn_coeff hΓ j) i).sub (he.contDiffOn_directionalDeriv (contDiffOn_coeff hΓ i) j)).add
    (((contDiffOn_coeff hΓ i).mul (contDiffOn_coeff hΓ j)).sub ((contDiffOn_coeff hΓ j).mul (contDiffOn_coeff hΓ i)))).sub
    (ContDiffOn.sum fun k _ => (he.contDiffOn_structureCoeff i j k).smul (contDiffOn_coeff hΓ k))
theorem Frame.IsSmoothOn.contDiffOn_curvatureTensor (he : e.IsSmoothOn U) (i j k l : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => e.curvatureTensor x i j k l) U := by
  unfold Frame.curvatureTensor
  exact contDiffOn_piLp_iff.1 ((contDiffOn_curvature he he.isMetricOn_torsionFreeMetricConnection.contDiffOn i j).clm_apply
    (contDiffOn_const (c := EuclideanSpace.single k (1 : ℝ)))) l
theorem Frame.IsSmoothOn.contDiffOn_scalarCurvature (he : e.IsSmoothOn U) : ContDiffOn ℝ ∞ e.scalarCurvature U := by
  unfold Frame.scalarCurvature Frame.contractedCurvature
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun i _ => he.contDiffOn_curvatureTensor i j j i

end MonopoleEquations
