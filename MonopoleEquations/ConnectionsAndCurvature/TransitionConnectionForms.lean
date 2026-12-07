import MonopoleEquations.ConnectionsAndCurvature.SelfDualDecompositionIdentities
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TransitionConnectionCovariance

def toQuaternionCLM : RealFourSpace →L[ℝ] ℍ := ∑ m : Fin 4, (EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).smulRight (quaternionBasis m)

theorem toQuaternionCLM_apply (v : RealFourSpace) : toQuaternionCLM v = ∑ m, v m • quaternionBasis m := by
  simp [toQuaternionCLM]

theorem toQuaternionCLM_toLp_quaternionCoords (t : ℍ) : toQuaternionCLM (WithLp.toLp 2 (quaternionCoords t)) = t := by
  rw [toQuaternionCLM_apply]; conv_rhs => rw [eq_sum_quaternionCoords_smul_quaternionBasis t]; rfl

def quaternionStarCLM : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c x => by ext <;> simp }

theorem quaternionStarCLM_apply (t : ℍ) : quaternionStarCLM t = star t := rfl

theorem toQuaternionCLM_leftRightMulCLM (p q : ℍ) (v : RealFourSpace) : toQuaternionCLM (leftRightMulCLM p q v) = p * toQuaternionCLM v * star q := by
  have hc : ∀ n, p * quaternionBasis n * star q = ∑ m, leftRightMulMatrix p q m n • quaternionBasis m := fun n => eq_sum_quaternionCoords_smul_quaternionBasis _
  rw [toQuaternionCLM_apply, toQuaternionCLM_apply, Finset.mul_sum, Finset.sum_mul]
  simp_rw [mul_smul_comm, smul_mul_assoc, hc, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [leftRightMulCLM, piLpCLM_apply, piLpProj_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_comm]

theorem toQuaternionCLM_torsionFreeMetricConnection (e : Frame) [Fact TwoFormDecomposition] (y : RealFourSpace) (j : Fin 4) (v : RealFourSpace) :
    toQuaternionCLM (e.torsionFreeMetricConnection y j v) = e.selfDualConnectionForm y j * toQuaternionCLM v - toQuaternionCLM v * e.antiSelfDualConnectionForm y j := by
  have hl : ∀ k, e.selfDualConnectionForm y j * quaternionBasis k - quaternionBasis k * e.antiSelfDualConnectionForm y j = ∑ m, e.connectionCoeff j k m y • quaternionBasis m := fun k => by
    conv_lhs => rw [eq_sum_quaternionCoords_smul_quaternionBasis (e.selfDualConnectionForm y j * quaternionBasis k - quaternionBasis k * e.antiSelfDualConnectionForm y j)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [(Fact.out : TwoFormDecomposition).connectionCoeff_eq_quaternionCoords e y j k m]
  rw [toQuaternionCLM_apply, toQuaternionCLM_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp_rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hl, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Frame.torsionFreeMetricConnection, Connection.cotangentTensor_apply, Pi.zero_apply, ContinuousLinearMap.zero_apply, zero_sub,
    neg_smul, Finset.sum_smul, ← Finset.sum_neg_distrib, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [e.connectionCoeff_swap_right j m k y, ← neg_smul]; congr 1; ring

theorem eq_zero_of_star_eq_neg_of_commute {α : ℍ} (hs : star α = -α) (h : ∀ t : ℍ, α * t = t * α) : α = 0 := by
  have h1 := h (quaternionMk 0 1 0 0)
  have h2 := h (quaternionMk 0 0 1 0)
  have hr := congrArg (fun q : ℍ => q.re) hs
  simp only [Quaternion.ext_iff, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, quaternionMk_re, quaternionMk_imI, quaternionMk_imJ, quaternionMk_imK] at h1 h2
  simp at hr
  ext <;> simp <;> linarith [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2]

theorem toQuaternionCLM_pullback_apply [Fact TwoFormDecomposition] (e' : Frame) (ψ : RealFourSpace → RealFourSpace) (O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (x : RealFourSpace)
    (i : Fin 4) (w : RealFourSpace) : toQuaternionCLM ((e'.torsionFreeMetricConnection.pullback ψ O) x i w) =
      (∑ j, O x (EuclideanSpace.single i 1) j • e'.selfDualConnectionForm (ψ x) j) * toQuaternionCLM w -
        toQuaternionCLM w * ∑ j, O x (EuclideanSpace.single i 1) j • e'.antiSelfDualConnectionForm (ψ x) j := by
  simp only [Connection.pullback, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, map_sum, map_smul, toQuaternionCLM_torsionFreeMetricConnection, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← Finset.sum_sub_distrib, ← smul_sub]

theorem mul_star_eq_one_of_mem_unitary {r s : ℕ} {z : SpinGaugeMonoid r s} (hz : z ∈ unitary (SpinGaugeMonoid r s)) :
    z.1 * star z.1 = 1 ∧ star z.1 * z.1 = 1 ∧ z.2.1 * star z.2.1 = 1 ∧ star z.2.1 * z.2.1 = 1 := by
  rw [Unitary.mem_iff] at hz
  obtain ⟨h1, h2⟩ := hz
  have a1 := congrArg Prod.fst h1
  have a2 := congrArg Prod.fst h2
  have b1 := congrArg (fun w => w.2.1) h1
  have b2 := congrArg (fun w => w.2.1) h2
  simp only [Prod.fst_mul, Prod.fst_star, Prod.fst_one, Prod.snd_mul, Prod.snd_star,
    Prod.snd_one] at a1 a2 b1 b2
  exact ⟨a2, a1, b2, b1⟩

theorem deriv_mul_star_add_mul_star_deriv_eq_zero {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace} {f : RealFourSpace → ℍ} (hU : IsOpen U) (hx : x ∈ U)
    (hf : DifferentiableAt ℝ f x) (hu : ∀ y ∈ U, f y * star (f y) = 1) (i : Fin 4) :
    e.directionalDeriv i f x * star (f x) + f x * star (e.directionalDeriv i f x) = 0 := by
  have hs : DifferentiableAt ℝ (fun y => quaternionStarCLM (f y)) x := quaternionStarCLM.differentiableAt.comp x hf
  have h1 := Frame.directionalDeriv_mul (e := e) (i := i) hf hs
  have h2 : e.directionalDeriv i (fun y => f y * quaternionStarCLM (f y)) x = 0 := by
    rw [Frame.directionalDeriv_congr (g := fun _ => (1 : ℍ))]
    · simp
    · filter_upwards [hU.mem_nhds hx] with y hy using hu y hy
  rw [h2, Frame.directionalDeriv_continuousLinearMap quaternionStarCLM hf] at h1
  simpa [quaternionStarCLM_apply] using h1.symm

theorem eq_conj_sub_deriv_mul_star_of_forall {p q D E a b a' b' : ℍ} (hpp : p * star p = 1) (hqq : q * star q = 1)
    (hD : D * star p + p * star D = 0) (ha : star a = -a) (ha' : star a' = -a')
    (heq : ∀ t : ℍ, star D * t * q + star p * t * E + a' * (star p * t * q) - star p * t * q * b' =
      star p * (a * t - t * b) * q) :
    a = p * a' * star p - D * star p ∧ b = q * b' * star q - E * star q := by
  set α := p * star D + p * a' * star p - a
  set β := q * b' * star q - E * star q - b
  have hab : ∀ t, α * t = t * β := fun t => by
    have k : α * t - t * β = (p * (star D * t * q + star p * t * E + a' * (star p * t * q) -
        star p * t * q * b') * star q - p * (star p * (a * t - t * b) * q) * star q) -
      (p * star D * t * (q * star q - 1) + (p * star p - 1) * t * E * star q +
        p * a' * star p * t * (q * star q - 1) - (p * star p - 1) * t * q * b' * star q) +
      (p * star p * (a * t - t * b) * (q * star q - 1) + (p * star p - 1) * (a * t - t * b)) := by
      simp only [α, β]; noncomm_ring
    rw [heq t, hpp, hqq] at k
    simp only [sub_self, mul_zero, zero_mul, add_zero] at k
    exact sub_eq_zero.1 k
  have hαβ : α = β := by simpa using hab 1
  have hs : star α = -α := by
    have h1 : star (p * star D) = -(p * star D) := by
      rw [star_mul, star_star]; exact eq_neg_of_add_eq_zero_left hD
    simp only [α, star_sub, star_add, star_mul, star_star, h1, ha, ha', mul_neg, neg_mul]
    noncomm_ring
  have h0 : α = 0 := eq_zero_of_star_eq_neg_of_commute hs fun t => by rw [hab t, hαβ]
  have hβ0 : β = 0 := hαβ ▸ h0
  have hpD : p * star D = -(D * star p) := eq_neg_of_add_eq_zero_right hD
  constructor
  · have := h0; simp only [α, hpD] at this
    exact ((sub_eq_zero.1 this).symm).trans (by noncomm_ring)
  · have := hβ0; simp only [β] at this
    exact (sub_eq_zero.1 this).symm

theorem connectionForms_eq_of_isTransition [Fact LocalIsometryNaturality] [Fact TwoFormDecomposition] {r s : ℕ} {e e' : Frame} {U U' : Set RealFourSpace}
    {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s} (h : IsTransition e U e' U' ψ k) {x : RealFourSpace} (hx : x ∈ U) (i : Fin 4) :
    e.selfDualConnectionForm x i = (k x).1 * (∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j •
        e'.selfDualConnectionForm (ψ x) j) * star (k x).1 - e.directionalDeriv i (fun y => (k y).1) x * star (k x).1 ∧
      e.antiSelfDualConnectionForm x i = (k x).2.1 * (∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j • e'.antiSelfDualConnectionForm (ψ x) j) *
        star (k x).2.1 - e.directionalDeriv i (fun y => (k y).2.1) x * star (k x).2.1 := by
  have he := h.isLocalIsometry.source_smoothOn
  have hU := he.isOpen
  have hkd : DifferentiableAt ℝ k x := he.differentiableAt h.contDiffOn hx
  have hpd : DifferentiableAt ℝ (fun y => (k y).1) x := hkd.fst
  have hqd : DifferentiableAt ℝ (fun y => (k y).2.1) x := hkd.snd.fst
  have hOd : DifferentiableAt ℝ (SpinGaugeMonoid.frameChange k) x :=
    he.differentiableAt ((Fact.out : LocalIsometryNaturality).contDiffOn_frameChange h.isLocalIsometry) hx
  have hu := mul_star_eq_one_of_mem_unitary (h.mem_unitary x hx)
  have hD := deriv_mul_star_add_mul_star_deriv_eq_zero (e := e) hU hx hpd (fun y hy => (mul_star_eq_one_of_mem_unitary (h.mem_unitary y hy)).1) i
  have hpar := ((Fact.out : LocalIsometryNaturality).isParallel_pullback_torsionFreeMetricConnection h.isLocalIsometry).frameDeriv_add_comp_eq_comp x hx i
  refine eq_conj_sub_deriv_mul_star_of_forall hu.1 hu.2.2.1 hD (e.star_selfDualConnectionForm x i) ?_ ?_
  · have hs : ∀ (c : ℝ) (z : ℍ), star (c • z) = c • star z := fun c z => by ext <;> simp
    simp only [star_sum, hs, e'.star_selfDualConnectionForm, smul_neg, Finset.sum_neg_distrib]
  · intro t
    set v : RealFourSpace := WithLp.toLp 2 (quaternionCoords t)
    have hv := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => toQuaternionCLM (L v)) hpar
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, map_add] at hv
    have hO : ∀ y w, toQuaternionCLM (SpinGaugeMonoid.frameChange k y w) = star (k y).1 * toQuaternionCLM w * (k y).2.1 := fun y w => by
      rw [SpinGaugeMonoid.frameChange, toQuaternionCLM_leftRightMulCLM, star_star]
    have hfun : (fun y => toQuaternionCLM (SpinGaugeMonoid.frameChange k y v)) = fun y => star (k y).1 * t * (k y).2.1 := by
      funext y; rw [hO, toQuaternionCLM_toLp_quaternionCoords]
    have hd1 : toQuaternionCLM (e.directionalDeriv i (SpinGaugeMonoid.frameChange k) x v) = star (e.directionalDeriv i (fun y => (k y).1) x) * t * (k x).2.1 +
        star (k x).1 * t * e.directionalDeriv i (fun y => (k y).2.1) x := by
      have c1 := Frame.directionalDeriv_clm_apply (e := e) (f := fun _ => v) hOd (differentiableAt_const v) i
      simp only [Frame.directionalDeriv_const, map_zero, add_zero] at c1
      have hsd : DifferentiableAt ℝ (fun y => star (k y).1) x := (quaternionStarCLM.differentiableAt.comp x hpd)
      have c2 := Frame.directionalDeriv_continuousLinearMap (e := e) toQuaternionCLM (hOd.clm_apply (differentiableAt_const v)) i
      rw [← c1, ← c2, hfun, Frame.directionalDeriv_mul (f := fun y => star (k y).1 * t) (g := fun y => (k y).2.1)
        (hsd.mul_const t) hqd, Frame.directionalDeriv_mul (f := fun y => star (k y).1) (g := fun _ => t) hsd
        (differentiableAt_const t), Frame.directionalDeriv_const, mul_zero, add_zero]
      rw [show (fun y => star (k y).1) = fun y => quaternionStarCLM (k y).1 from rfl, Frame.directionalDeriv_continuousLinearMap quaternionStarCLM hpd]
      rfl
    rw [hd1, toQuaternionCLM_pullback_apply, hO, hO, toQuaternionCLM_torsionFreeMetricConnection, toQuaternionCLM_toLp_quaternionCoords] at hv
    rw [← hv]; noncomm_ring

end TransitionConnectionCovariance
end MonopoleEquations
