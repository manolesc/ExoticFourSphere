import MonopoleEquations.BubblingCompactness.ScaleWeightedJetBounds
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CovariantDerivCommutatorExpansion
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {x : RealFourSpace}

theorem contDiffOn_basisVector (he : e.IsSmoothOn U) (i : Fin 4) : ContDiffOn ℝ ∞ (e.basisVector i) U :=
  he.contDiffOn.clm_apply contDiffOn_const

theorem contDiffOn_directionalDeriv {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (he : e.IsSmoothOn U) (i : Fin 4)
    {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (e.directionalDeriv i f) U :=
  (hf.fderiv_of_isOpen he.isOpen (by simp)).clm_apply (contDiffOn_basisVector he i)

theorem contDiffOn_connection_apply (hΓ : ContDiffOn ℝ ∞ Γ U) (i : Fin 4) : ContDiffOn ℝ ∞ (fun y => Γ y i) U :=
  contDiffOn_pi.1 hΓ i

theorem contDiffOn_covariantDerivAlong (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (i : Fin 4) {v : RealFourSpace → W}
    (hv : ContDiffOn ℝ ∞ v U) : ContDiffOn ℝ ∞ (covariantDerivAlong e Γ i v) U :=
  (contDiffOn_directionalDeriv he i hv).add ((contDiffOn_connection_apply hΓ i).clm_apply hv)

theorem contDiffOn_iteratedCovariantDerivAlong (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) {u : RealFourSpace → W}
    (hu : ContDiffOn ℝ ∞ u U) : ∀ I, ContDiffOn ℝ ∞ (iteratedCovariantDerivAlong e Γ I u) U
  | [] => hu
  | i :: I => contDiffOn_covariantDerivAlong he hΓ i (contDiffOn_iteratedCovariantDerivAlong he hΓ hu I)

theorem differentiableAt_of_contDiffOn {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (hU : IsOpen U) {f : RealFourSpace → A}
    (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

theorem directionalDeriv_directionalDeriv_eq (he : e.IsSmoothOn U) {v : RealFourSpace → W} (hv : ContDiffOn ℝ ∞ v U) (hx : x ∈ U) (i j : Fin 4) :
    e.directionalDeriv i (e.directionalDeriv j v) x = fderiv ℝ (fderiv ℝ v) x (e.basisVector i x) (e.basisVector j x) +
      fderiv ℝ v x (fderiv ℝ (e.basisVector j) x (e.basisVector i x)) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ v) x :=
    differentiableAt_of_contDiffOn he.isOpen (hv.fderiv_of_isOpen he.isOpen (by simp)) hx
  have h2 : DifferentiableAt ℝ (e.basisVector j) x := differentiableAt_of_contDiffOn he.isOpen (contDiffOn_basisVector he j) hx
  change fderiv ℝ (fun y => fderiv ℝ v y (e.basisVector j y)) x (e.basisVector i x) = _
  rw [fderiv_clm_apply h1 h2]
  simp [add_comm]

theorem directionalDeriv_connection_apply (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) {v : RealFourSpace → W} (hv : ContDiffOn ℝ ∞ v U)
    (hx : x ∈ U) (i j : Fin 4) :
    e.directionalDeriv i (fun y => Γ y j (v y)) x = e.directionalDeriv i (fun y => Γ y j) x (v x) + Γ x j (e.directionalDeriv i v x) := by
  have h1 : DifferentiableAt ℝ (fun y => Γ y j) x := differentiableAt_of_contDiffOn he.isOpen (contDiffOn_connection_apply hΓ j) hx
  have h2 : DifferentiableAt ℝ v x := differentiableAt_of_contDiffOn he.isOpen hv hx
  simp only [Frame.directionalDeriv]
  rw [fderiv_clm_apply h1 h2]
  simp [add_comm]

theorem covariantDerivAlong_covariantDerivAlong_eq (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) {u : RealFourSpace → W}
    (hu : ContDiffOn ℝ ∞ u U) (hx : x ∈ U) (i j : Fin 4) :
    covariantDerivAlong e Γ i (covariantDerivAlong e Γ j u) x = fderiv ℝ (fderiv ℝ u) x (e.basisVector i x) (e.basisVector j x) +
      fderiv ℝ u x (fderiv ℝ (e.basisVector j) x (e.basisVector i x)) + e.directionalDeriv i (fun y => Γ y j) x (u x) +
      Γ x j (e.directionalDeriv i u x) + Γ x i (e.directionalDeriv j u x) + Γ x i (Γ x j (u x)) := by
  have h1 : DifferentiableAt ℝ (e.directionalDeriv j u) x := differentiableAt_of_contDiffOn he.isOpen (contDiffOn_directionalDeriv he j hu) hx
  have h2 : DifferentiableAt ℝ (fun y => Γ y j (u y)) x :=
    differentiableAt_of_contDiffOn he.isOpen ((contDiffOn_connection_apply hΓ j).clm_apply hu) hx
  have hd : e.directionalDeriv i (covariantDerivAlong e Γ j u) x = e.directionalDeriv i (e.directionalDeriv j u) x + e.directionalDeriv i (fun y => Γ y j (u y)) x := by
    change fderiv ℝ (fun y => e.directionalDeriv j u y + Γ y j (u y)) x (e.basisVector i x) = _
    rw [fderiv_fun_add h1 h2]
    rfl
  rw [show covariantDerivAlong e Γ i (covariantDerivAlong e Γ j u) x = e.directionalDeriv i (covariantDerivAlong e Γ j u) x + Γ x i (covariantDerivAlong e Γ j u x) from rfl,
    hd, directionalDeriv_directionalDeriv_eq he hu hx, directionalDeriv_connection_apply he hΓ hu hx]
  simp only [covariantDerivAlong, map_add]
  abel

theorem sum_coframe_smul_basisVector (he : e.IsSmoothOn U) (hx : x ∈ U) (v : RealFourSpace) :
    ∑ k, e.coframe x v k • e.basisVector k x = v := by
  have hw : ∀ w : RealFourSpace, ∑ k, w k • EuclideanSpace.single k (1 : ℝ) = w := by
    intro w; ext m; simp [Pi.single_apply, mul_ite]
  calc ∑ k, e.coframe x v k • e.basisVector k x = e x (∑ k, e.coframe x v k • EuclideanSpace.single k (1 : ℝ)) := by
        simp [Frame.basisVector, map_sum, map_smul]
    _ = v := by rw [hw]; exact (he.isInvertible x hx).self_apply_inverse v

theorem fderiv_sub_fderiv_eq_sum_structureCoeff_smul (he : e.IsSmoothOn U) {u : RealFourSpace → W} (hx : x ∈ U) (i j : Fin 4) :
    fderiv ℝ u x (fderiv ℝ (e.basisVector j) x (e.basisVector i x)) - fderiv ℝ u x (fderiv ℝ (e.basisVector i) x (e.basisVector j x)) =
      ∑ k, e.structureCoeff i j k x • e.directionalDeriv k u x := by
  rw [← map_sub]
  have h := sum_coframe_smul_basisVector he hx (VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) x)
  simp only [VectorField.lieBracket] at h
  conv_lhs => rw [← h]
  simp [Frame.structureCoeff, Frame.directionalDeriv, VectorField.lieBracket, map_sum, map_smul]

theorem covariantDerivAlong_commutator_eq (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) {u : RealFourSpace → W}
    (hu : ContDiffOn ℝ ∞ u U) (hx : x ∈ U) (i j : Fin 4) :
    covariantDerivAlong e Γ i (covariantDerivAlong e Γ j u) x - covariantDerivAlong e Γ j (covariantDerivAlong e Γ i u) x =
      curvature e Γ x i j (u x) + ∑ k, e.structureCoeff i j k x • covariantDerivAlong e Γ k u x := by
  have hsym : fderiv ℝ (fderiv ℝ u) x (e.basisVector i x) (e.basisVector j x) =
      fderiv ℝ (fderiv ℝ u) x (e.basisVector j x) (e.basisVector i x) :=
    (hu.contDiffAt (he.isOpen.mem_nhds hx)).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top) _ _
  have hlb := fderiv_sub_fderiv_eq_sum_structureCoeff_smul (u := u) he hx i j
  rw [covariantDerivAlong_covariantDerivAlong_eq he hΓ hu hx i j, covariantDerivAlong_covariantDerivAlong_eq he hΓ hu hx j i]
  simp only [curvature, covariantDerivAlong, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_add, Finset.sum_add_distrib]
  rw [hsym, ← hlb]
  abel

theorem directionalDeriv_inner (he : e.IsSmoothOn U) (hM : Γ.IsMetricOn U) {v w : RealFourSpace → W} (hv : ContDiffOn ℝ ∞ v U)
    (hw : ContDiffOn ℝ ∞ w U) (hx : x ∈ U) (i : Fin 4) :
    e.directionalDeriv i (fun y => ⟪v y, w y⟫) x = ⟪covariantDerivAlong e Γ i v x, w x⟫ + ⟪v x, covariantDerivAlong e Γ i w x⟫ := by
  simp only [Frame.directionalDeriv]
  rw [fderiv_inner_apply ℝ (differentiableAt_of_contDiffOn he.isOpen hv hx) (differentiableAt_of_contDiffOn he.isOpen hw hx)]
  simp only [covariantDerivAlong, Frame.directionalDeriv, inner_add_left, inner_add_right]
  rw [hM.inner_apply_eq_neg x hx]
  ring

theorem fun_norm_sq_eq_inner_self (u : RealFourSpace → W) : (fun y => ‖u y‖ ^ 2) = fun y => ⟪u y, u y⟫ :=
  funext fun y => (real_inner_self_eq_norm_sq _).symm

theorem directionalDeriv_norm_sq (he : e.IsSmoothOn U) (hM : Γ.IsMetricOn U) {u : RealFourSpace → W} (hu : ContDiffOn ℝ ∞ u U)
    (hx : x ∈ U) (i : Fin 4) : e.directionalDeriv i (fun y => ‖u y‖ ^ 2) x = 2 * ⟪u x, covariantDerivAlong e Γ i u x⟫ := by
  rw [fun_norm_sq_eq_inner_self, directionalDeriv_inner he hM hu hu hx, real_inner_comm]
  ring

theorem frameSumSecondDeriv_norm_sq (he : e.IsSmoothOn U) (hM : Γ.IsMetricOn U) {u : RealFourSpace → W} (hu : ContDiffOn ℝ ∞ u U)
    (hx : x ∈ U) : frameSumSecondDeriv e (fun y => ‖u y‖ ^ 2) x =
      2 * ∑ i, ‖covariantDerivAlong e Γ i u x‖ ^ 2 + 2 * ⟪u x, sumCovariantDerivSq e Γ u x⟫ := by
  have hi : ∀ i, e.directionalDeriv i (e.directionalDeriv i (fun y => ‖u y‖ ^ 2)) x =
      2 * (‖covariantDerivAlong e Γ i u x‖ ^ 2 + ⟪u x, covariantDerivAlong e Γ i (covariantDerivAlong e Γ i u) x⟫) := by
    intro i
    have hc := contDiffOn_covariantDerivAlong he hM.contDiffOn i hu
    have hev : e.directionalDeriv i (fun y => ‖u y‖ ^ 2) =ᶠ[𝓝 x] fun y => 2 * ⟪u y, covariantDerivAlong e Γ i u y⟫ :=
      Filter.eventually_of_mem (he.isOpen.mem_nhds hx) fun _ hy => directionalDeriv_norm_sq he hM hu hy i
    have hdi : DifferentiableAt ℝ (fun y => ⟪u y, covariantDerivAlong e Γ i u y⟫) x :=
      (differentiableAt_of_contDiffOn he.isOpen hu hx).inner ℝ (differentiableAt_of_contDiffOn he.isOpen hc hx)
    simp only [Frame.directionalDeriv] at hev ⊢
    rw [hev.fderiv_eq, fderiv_const_mul hdi]
    have := directionalDeriv_inner he hM hu hc hx i
    simp only [Frame.directionalDeriv] at this
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, this, real_inner_self_eq_norm_sq]
  simp only [frameSumSecondDeriv, hi, sumCovariantDerivSq, inner_sum, Finset.mul_sum, Finset.sum_add_distrib, mul_add]

end CovariantDerivCommutatorExpansion

theorem covariantDerivCommutatorIdentities_holds : CovariantDerivCommutatorIdentities := by
  intro W _ _ e U Γ u he hΓ hu
  exact ⟨CovariantDerivCommutatorExpansion.contDiffOn_iteratedCovariantDerivAlong he hΓ hu, fun x hx i j => CovariantDerivCommutatorExpansion.covariantDerivAlong_commutator_eq he hΓ hu hx i j,
    fun hM x hx => ⟨fun i => CovariantDerivCommutatorExpansion.directionalDeriv_norm_sq he hM hu hx i, CovariantDerivCommutatorExpansion.frameSumSecondDeriv_norm_sq he hM hu hx⟩⟩

instance instFactCovariantDerivCommutatorIdentities : Fact CovariantDerivCommutatorIdentities := ⟨covariantDerivCommutatorIdentities_holds⟩

end MonopoleEquations
