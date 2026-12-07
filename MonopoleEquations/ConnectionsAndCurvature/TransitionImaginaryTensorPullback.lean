import MonopoleEquations.ConnectionsAndCurvature.TransitionAdjointConnectionPullback
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TransitionConnectionCovariance
variable {r s : ℕ} {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

def imCoordCLM (a : Fin 3) : ℍ →L[ℝ] ℝ := innerSL ℝ (imaginaryUnits a)

theorem imCoordCLM_apply (a : Fin 3) (z : ℍ) : imCoordCLM a z = imCoords z a := by
  rw [QuaternionicConnectionTensor.imCoords_eq_inner]; rfl

theorem conjImMatrix_eq_imCoordCLM (z : ℍ) (a b : Fin 3) : conjImMatrix z a b = imCoordCLM a (z * imaginaryUnits b * star z) := by
  rw [imCoordCLM_apply]; rfl

theorem contDiff_conjImMatrix (a b : Fin 3) : ContDiff ℝ ∞ (fun z : ℍ => conjImMatrix z a b) := by
  simp_rw [conjImMatrix_eq_imCoordCLM]
  exact (imCoordCLM a).contDiff.comp ((contDiff_id.mul contDiff_const).mul quaternionStarCLM.contDiff)

theorem commutator_imaginaryUnits_eq_sum (z : ℍ) (b : Fin 3) :
    z * imaginaryUnits b - imaginaryUnits b * z = ∑ c, imCoords (z * imaginaryUnits b - imaginaryUnits b * z) c • imaginaryUnits c := by
  fin_cases b <;> ext <;> simp [imaginaryUnits, imCoords, Fin.sum_univ_three]

theorem conj_commutator_eq_of_star_mul_self_eq_one {p D a' sp I : ℍ} (hpp : star p * p = 1) (hD : D * star p + p * star D = 0)
    (hsp : sp = p * a' * star p - D * star p) :
    (D * I * star p + p * I * star D) + (sp * (p * I * star p) - p * I * star p * sp) =
      p * (a' * I - I * a') * star p := by
  rw [← sub_eq_zero]
  have k : (D * I * star p + p * I * star D) + (sp * (p * I * star p) - p * I * star p * sp) -
      p * (a' * I - I * a') * star p =
      (sp - (p * a' * star p - D * star p)) * (p * I * star p) -
        p * I * star p * (sp - (p * a' * star p - D * star p)) +
      p * a' * (star p * p - 1) * I * star p - D * (star p * p - 1) * I * star p -
        p * I * (star p * p - 1) * a' * star p +
      p * I * (star p * (D * star p + p * star D) - (star p * p - 1) * star D) := by noncomm_ring
  rw [k, hpp, hD, hsp]; simp

theorem directionalDeriv_conjImMatrix {e : Frame} {x : RealFourSpace} {f : RealFourSpace → ℍ} (hf : DifferentiableAt ℝ f x) (i : Fin 4)
    (a c : Fin 3) : e.directionalDeriv i (fun y => conjImMatrix (f y) a c) x =
      imCoords (e.directionalDeriv i f x * imaginaryUnits c * star (f x) + f x * imaginaryUnits c * star (e.directionalDeriv i f x)) a := by
  have hs : DifferentiableAt ℝ (fun y => quaternionStarCLM (f y)) x := quaternionStarCLM.differentiableAt.comp x hf
  have hm : DifferentiableAt ℝ (fun y => f y * imaginaryUnits c * quaternionStarCLM (f y)) x := (hf.mul_const _).mul hs
  rw [show (fun y => conjImMatrix (f y) a c) = fun y => imCoordCLM a (f y * imaginaryUnits c * quaternionStarCLM (f y)) from
    funext fun y => conjImMatrix_eq_imCoordCLM _ _ _, Frame.directionalDeriv_continuousLinearMap (imCoordCLM a) hm,
    Frame.directionalDeriv_mul (f := fun y => f y * imaginaryUnits c) (g := fun y => quaternionStarCLM (f y)) (hf.mul_const _) hs,
    Frame.directionalDeriv_mul (f := f) (g := fun _ => imaginaryUnits c) hf (differentiableAt_const _), Frame.directionalDeriv_continuousLinearMap quaternionStarCLM hf,
    Frame.directionalDeriv_const, mul_zero, add_zero, imCoordCLM_apply]
  rfl

theorem conjImMatrix_intertwines_commutator {sp a' p D : ℍ} (hpp : star p * p = 1) (hD : D * star p + p * star D = 0)
    (hsp : sp = p * a' * star p - D * star p) (a c : Fin 3) :
    imCoords (D * imaginaryUnits c * star p + p * imaginaryUnits c * star D) a +
      ∑ b, imCoords (sp * imaginaryUnits b - imaginaryUnits b * sp) a * conjImMatrix p b c =
      ∑ b, conjImMatrix p a b * imCoords (a' * imaginaryUnits c - imaginaryUnits c * a') b := by
  have h := congrArg (imCoordCLM a) (conj_commutator_eq_of_star_mul_self_eq_one (I := imaginaryUnits c) hpp hD hsp)
  rw [mul_imaginaryUnits_mul_star p c, commutator_imaginaryUnits_eq_sum a' c] at h
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← Finset.sum_sub_distrib, ← smul_sub, map_add, map_sum, map_smul, imCoordCLM_apply,
    smul_eq_mul] at h
  have e1 : imCoords (D * imaginaryUnits c * star p + p * imaginaryUnits c * star D) a =
      imCoords (D * imaginaryUnits c * star p) a + imCoords (p * imaginaryUnits c * star D) a := by
    rw [← imCoordCLM_apply, map_add, imCoordCLM_apply, imCoordCLM_apply]
  rw [e1, show ∑ b, imCoords (sp * imaginaryUnits b - imaginaryUnits b * sp) a * conjImMatrix p b c =
    ∑ b, conjImMatrix p b c * imCoords (sp * imaginaryUnits b - imaginaryUnits b * sp) a from Finset.sum_congr rfl fun b _ => mul_comm _ _,
    h]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm]; rfl

theorem selfDualTensorMap_apply (q : ℍ) (κ : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap q κ w a = ∑ b, conjImMatrix q a b • κ (w b) := by
  simp [selfDualTensorMap]

theorem pullback_imaginaryTensor_apply (Γ' : Connection W) (sp' : RealFourSpace → Fin 4 → ℍ) (ψ : RealFourSpace → RealFourSpace) (O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace))
    (x : RealFourSpace) (i : Fin 4) (w : SelfDualTensor W) (b : Fin 3) :
    (Γ'.imaginaryTensor sp').pullback ψ O x i w b = Γ'.pullback ψ O x i (w b) +
      ∑ c, imCoords ((∑ j, O x (EuclideanSpace.single i 1) j • sp' (ψ x) j) * imaginaryUnits c -
        imaginaryUnits c * (∑ j, O x (EuclideanSpace.single i 1) j • sp' (ψ x) j)) b • w c := by
  have hq : ∀ c, imCoords ((∑ j, O x (EuclideanSpace.single i 1) j • sp' (ψ x) j) * imaginaryUnits c -
      imaginaryUnits c * (∑ j, O x (EuclideanSpace.single i 1) j • sp' (ψ x) j)) b =
      ∑ j, O x (EuclideanSpace.single i 1) j * imCoords (sp' (ψ x) j * imaginaryUnits c - imaginaryUnits c * sp' (ψ x) j) b := by
    intro c
    simp only [← imCoordCLM_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      ← Finset.sum_sub_distrib, ← smul_sub, map_sum, map_smul, smul_eq_mul]
  change piLpProj W b (((Γ'.imaginaryTensor sp').pullback ψ O x i) w) = _
  simp only [hq, Connection.pullback, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, map_sum, map_smul, piLpProj_apply,
    QuaternionicConnectionTensor.imaginaryTensor_apply, smul_add, Finset.sum_add_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul]
  congr 1
  exact Finset.sum_comm

theorem isParallel_imaginaryTensor_pullback {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s} {Γ : Connection W}
    {Γ' : Connection W'} {κ : RealFourSpace → (W' →L[ℝ] W)} (h : IsTransition e U e' U' ψ k)
    (hκ : IsParallel e U (Γ'.pullback ψ (SpinGaugeMonoid.frameChange k)) Γ κ) (σ : SpinGaugeMonoid r s →L[ℝ] ℍ) (sp sp' : RealFourSpace → Fin 4 → ℍ)
    (hu : ∀ x ∈ U, σ (k x) * star (σ (k x)) = 1 ∧ star (σ (k x)) * σ (k x) = 1)
    (hsp : ∀ x ∈ U, ∀ i, sp x i = σ (k x) * (∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j •
      sp' (ψ x) j) * star (σ (k x)) - e.directionalDeriv i (fun y => σ (k y)) x * star (σ (k x))) :
    IsParallel e U ((Γ'.imaginaryTensor sp').pullback ψ (SpinGaugeMonoid.frameChange k)) (Γ.imaginaryTensor sp) fun x => selfDualTensorMap (σ (k x)) (κ x) := by
  have he := h.isLocalIsometry.source_smoothOn
  have hF : ContDiffOn ℝ ∞ (fun x => selfDualTensorMap (σ (k x)) (κ x)) U := by
    unfold selfDualTensorMap
    exact contDiffOn_piLpCLM fun a => ContDiffOn.sum fun b _ =>
      (((contDiff_conjImMatrix a b).comp σ.contDiff).comp_contDiffOn h.contDiffOn).smul
        (hκ.contDiffOn.clm_comp contDiffOn_const)
  refine ⟨hF, fun x hx i => ?_⟩
  have hkd : DifferentiableAt ℝ k x := he.differentiableAt h.contDiffOn hx
  have hsd : DifferentiableAt ℝ (fun y => σ (k y)) x := σ.differentiableAt.comp x hkd
  have hFd : DifferentiableAt ℝ (fun x => selfDualTensorMap (σ (k x)) (κ x)) x := he.differentiableAt hF hx
  have hκd : DifferentiableAt ℝ κ x := he.differentiableAt hκ.contDiffOn hx
  have hD := deriv_mul_star_add_mul_star_deriv_eq_zero (e := e) he.isOpen hx hsd (fun y hy => (hu y hy).1) i
  have hM := conjImMatrix_intertwines_commutator (hu x hx).2 hD (hsp x hx i)
  have hκe := hκ.frameDeriv_add_comp_eq_comp x hx i
  refine ContinuousLinearMap.ext fun w => PiLp.ext fun a => ?_
  have hκb : ∀ b, e.directionalDeriv i κ x (w b) + Γ x i (κ x (w b)) =
      κ x (Γ'.pullback ψ (SpinGaugeMonoid.frameChange k) x i (w b)) := fun b => by
    have := congrArg (fun L : W' →L[ℝ] W => L (w b)) hκe
    simpa using this
  have hdκ : ∀ b, e.directionalDeriv i (fun y => κ y (w b)) x = e.directionalDeriv i κ x (w b) := fun b => by
    have := Frame.directionalDeriv_clm_apply (e := e) (f := fun _ => w b) hκd (differentiableAt_const _) i
    simpa using this
  have hd : (e.directionalDeriv i (fun x => selfDualTensorMap (σ (k x)) (κ x)) x w) a =
      ∑ b, (imCoords (e.directionalDeriv i (fun y => σ (k y)) x * imaginaryUnits b * star (σ (k x)) +
        σ (k x) * imaginaryUnits b * star (e.directionalDeriv i (fun y => σ (k y)) x)) a • κ x (w b) +
        conjImMatrix (σ (k x)) a b • e.directionalDeriv i κ x (w b)) := by
    have c1 := Frame.directionalDeriv_clm_apply (e := e) (f := fun _ => w) hFd (differentiableAt_const w) i
    simp only [Frame.directionalDeriv_const, map_zero, add_zero] at c1
    rw [← c1, Frame.directionalDeriv_piLp_apply (hFd.clm_apply (differentiableAt_const w))]
    simp only [selfDualTensorMap_apply]
    rw [Frame.directionalDeriv_sum]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Frame.directionalDeriv_smul (φ := fun y => conjImMatrix (σ (k y)) a b) (f := fun y => κ y (w b))
        (((contDiff_conjImMatrix a b).differentiable (by simp) _).comp x hsd)
        (hκd.clm_apply (differentiableAt_const _)), directionalDeriv_conjImMatrix hsd, hdκ]
    · intro b _
      exact (((contDiff_conjImMatrix a b).differentiable (by simp) _).comp x hsd).smul
        (hκd.clm_apply (differentiableAt_const _))
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, PiLp.add_apply]
  rw [hd, QuaternionicConnectionTensor.imaginaryTensor_apply, selfDualTensorMap_apply, selfDualTensorMap_apply]
  simp only [pullback_imaginaryTensor_apply, selfDualTensorMap_apply, map_add, map_sum, map_smul]
  simp only [Fin.sum_univ_three] at hM ⊢
  linear_combination (norm := module) conjImMatrix (σ (k x)) a 0 • hκb 0 + conjImMatrix (σ (k x)) a 1 • hκb 1 +
    conjImMatrix (σ (k x)) a 2 • hκb 2 + hM a 0 • κ x (w 0) + hM a 1 • κ x (w 1) + hM a 2 • κ x (w 2)

end TransitionConnectionCovariance
end MonopoleEquations
