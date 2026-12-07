import MonopoleEquations.ConnectionsAndCurvature.SelfDualCurrentUnitaryInvariance
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.SelfDualCurrentCovariance
open MonopoleEquations

variable {r s : ℕ} {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid r s}

theorem norm_eq_one_and_mem_unitary_of_isTransition (hT : IsTransition e U e' U' ψ k) {x : RealFourSpace} (hx : x ∈ U) :
    ‖(k x).1‖ = 1 ∧ ‖(k x).2.1‖ = 1 ∧ (k x).2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  obtain ⟨h1, h2⟩ := Unitary.mem_iff.1 (hT.mem_unitary x hx)
  have a1 : star (k x).1 * (k x).1 = 1 := by simpa using congrArg (fun z : SpinGaugeMonoid r s => z.1) h1
  have a2 : star (k x).2.1 * (k x).2.1 = 1 := by simpa using congrArg (fun z : SpinGaugeMonoid r s => z.2.1) h1
  have a3 : star (k x).2.2 * (k x).2.2 = 1 := by simpa using congrArg (fun z : SpinGaugeMonoid r s => z.2.2) h1
  have a4 : (k x).2.2 * star (k x).2.2 = 1 := by simpa using congrArg (fun z : SpinGaugeMonoid r s => z.2.2) h2
  exact ⟨(QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm _).1 a1, (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm _).1 a2, Unitary.mem_iff.2 ⟨a3, a4⟩⟩

theorem eventually_imJ_imK_eq_zero_or_re_imI_eq_zero (hT : IsTransition e U e' U' ψ k) (hN : ∀ x ∈ U, NormalizesImagI (k x).1) {x : RealFourSpace} (hx : x ∈ U) :
    (∀ᶠ y in 𝓝 x, (k y).1.imJ = 0 ∧ (k y).1.imK = 0) ∨
      (∀ᶠ y in 𝓝 x, (k y).1.re = 0 ∧ (k y).1.imI = 0) := by
  have hU : U ∈ 𝓝 x := hT.isLocalIsometry.source_smoothOn.isOpen.mem_nhds hx
  have hc : ContinuousAt (fun y => (k y).1) x := (hT.contDiffOn.continuousOn.continuousAt hU).fst
  have h2 := sq_re_add_sq_imI_add_sq_imJ_add_sq_imK_of_norm_eq_one (norm_eq_one_and_mem_unitary_of_isTransition hT hx).1
  rcases hN x hx with ⟨h1, h3⟩ | ⟨h1, h3⟩
  · left
    have hcont : ContinuousAt (fun y => (k y).1.re ^ 2 + (k y).1.imI ^ 2) x :=
      ((Quaternion.continuous_re.continuousAt.comp hc).pow 2).add
        ((Quaternion.continuous_imI.continuousAt.comp hc).pow 2)
    have hv : (1 / 2 : ℝ) < (k x).1.re ^ 2 + (k x).1.imI ^ 2 := by
      rw [h1, h3] at h2; linarith
    filter_upwards [hcont.eventually (Ioi_mem_nhds hv), hU] with y hy hyU
    rcases hN y hyU with h | ⟨a, b⟩
    · exact h
    · exfalso; simp only [Set.mem_Ioi, a, b] at hy; norm_num at hy
  · right
    have hcont : ContinuousAt (fun y => (k y).1.imJ ^ 2 + (k y).1.imK ^ 2) x :=
      ((Quaternion.continuous_imJ.continuousAt.comp hc).pow 2).add
        ((Quaternion.continuous_imK.continuousAt.comp hc).pow 2)
    have hv : (1 / 2 : ℝ) < (k x).1.imJ ^ 2 + (k x).1.imK ^ 2 := by
      rw [h1, h3] at h2; linarith
    filter_upwards [hcont.eventually (Ioi_mem_nhds hv), hU] with y hy hyU
    rcases hN y hyU with ⟨a, b⟩ | h
    · exfalso; simp only [Set.mem_Ioi, a, b] at hy; norm_num at hy
    · exact h

theorem directionalDeriv_eq_zero_of_eventually_eq_zero {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {φ : RealFourSpace → A} {x : RealFourSpace}
    (h : ∀ᶠ y in 𝓝 x, φ y = 0) (i : Fin 4) : e.directionalDeriv i φ x = 0 := by
  rw [Frame.directionalDeriv_congr (g := fun _ => (0 : A)) h]; exact Frame.directionalDeriv_const _ _

theorem directionalDeriv_inner_const (c : ℍ) {f : RealFourSpace → ℍ} {x : RealFourSpace} (hf : DifferentiableAt ℝ f x) (i : Fin 4) :
    e.directionalDeriv i (fun y => ⟪c, f y⟫) x = ⟪c, e.directionalDeriv i f x⟫ := by
  have := Frame.directionalDeriv_continuousLinearMap (e := e) (innerSL ℝ c) hf i
  simpa using this

theorem directionalDeriv_mul_star_imJ_imK_eq_zero (hT : IsTransition e U e' U' ψ k) (hN : ∀ x ∈ U, NormalizesImagI (k x).1) {x : RealFourSpace} (hx : x ∈ U)
    (i : Fin 4) : (e.directionalDeriv i (fun y => (k y).1) x * star (k x).1).imJ = 0 ∧
      (e.directionalDeriv i (fun y => (k y).1) x * star (k x).1).imK = 0 := by
  have hd : DifferentiableAt ℝ (fun y => (k y).1) x := (hT.isLocalIsometry.source_smoothOn.differentiableAt hT.contDiffOn hx).fst
  have comp : ∀ c : ℍ, ⟪c, e.directionalDeriv i (fun y => (k y).1) x⟫ = e.directionalDeriv i (fun y => ⟪c, (k y).1⟫) x :=
    fun c => (directionalDeriv_inner_const c hd i).symm
  rcases eventually_imJ_imK_eq_zero_or_re_imI_eq_zero hT hN hx with hev | hev
  · have hJ : (e.directionalDeriv i (fun y => (k y).1) x).imJ = 0 := by
      have := comp (imaginaryUnits 1); simp only [quaternion_inner_eq_coords, imaginaryUnits] at this; simp at this; rw [this]
      exact directionalDeriv_eq_zero_of_eventually_eq_zero (hev.mono fun y hy => by simp [quaternion_inner_eq_coords, imaginaryUnits, hy.1]) i
    have hK : (e.directionalDeriv i (fun y => (k y).1) x).imK = 0 := by
      have := comp (imaginaryUnits 2); simp only [quaternion_inner_eq_coords, imaginaryUnits] at this; simp at this; rw [this]
      exact directionalDeriv_eq_zero_of_eventually_eq_zero (hev.mono fun y hy => by simp [quaternion_inner_eq_coords, imaginaryUnits, hy.2]) i
    obtain ⟨h1, h2⟩ := hev.self_of_nhds
    constructor <;> simp [Quaternion.imJ_mul, Quaternion.imK_mul, hJ, hK, h1, h2]
  · have hR : (e.directionalDeriv i (fun y => (k y).1) x).re = 0 := by
      have := comp 1; simp only [quaternion_inner_eq_coords] at this; simp at this; rw [this]
      exact directionalDeriv_eq_zero_of_eventually_eq_zero (hev.mono fun y hy => by simp [quaternion_inner_eq_coords, hy.1]) i
    have hI : (e.directionalDeriv i (fun y => (k y).1) x).imI = 0 := by
      have := comp (imaginaryUnits 0); simp only [quaternion_inner_eq_coords, imaginaryUnits] at this; simp at this; rw [this]
      exact directionalDeriv_eq_zero_of_eventually_eq_zero (hev.mono fun y hy => by simp [quaternion_inner_eq_coords, imaginaryUnits, hy.2]) i
    obtain ⟨h1, h2⟩ := hev.self_of_nhds
    constructor <;> simp [Quaternion.imJ_mul, Quaternion.imK_mul, hR, hI, h1, h2]

end MonopoleEquations.SelfDualCurrentCovariance
