import MonopoleEquations.ConnectionsAndCurvature.QuaternionAdjointActionCoordinates
import MonopoleEquations.ConnectionsAndCurvature.CurvatureSymmetryComponents
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace SelfDualFormCurvature

section
variable {A A' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
  [NormedSpace ℝ A'] {e : Frame} {x : RealFourSpace}
theorem directionalDeriv_clm_apply {L : RealFourSpace → (A →L[ℝ] A')} (hL : DifferentiableAt ℝ L x) (i : Fin 4) (v : A) :
    e.directionalDeriv i L x v = e.directionalDeriv i (fun y => L y v) x := by
  have h := Frame.directionalDeriv_clm_apply (e := e) (i := i) hL (differentiableAt_const v)
  simp only [Frame.directionalDeriv_const, map_zero, add_zero] at h
  exact h.symm
theorem directionalDeriv_smul_const {φ : RealFourSpace → ℝ} (hφ : DifferentiableAt ℝ φ x) (i : Fin 4) (v : A) :
    e.directionalDeriv i (fun y => φ y • v) x = e.directionalDeriv i φ x • v := by
  have h := Frame.directionalDeriv_smul (e := e) (i := i) hφ (differentiableAt_const v)
  simpa using h
theorem directionalDeriv_div_four {f : RealFourSpace → ℝ} (i : Fin 4) : e.directionalDeriv i (fun y => f y / 4) x = e.directionalDeriv i f x / 4 := by
  have h : (fun y => f y / 4) = fun y => (1 / 4 : ℝ) • f y := by funext y; simp; ring
  rw [h, Frame.directionalDeriv_const_smul]; simp; ring
end

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
  {x : RealFourSpace} {Γ : Connection W}

theorem piLp_finset_sum_apply {ι κ : Type} [Fintype ι] (s : Finset κ) (f : κ → PiLp 2 (fun _ : ι => W))
    (j : ι) : (∑ n ∈ s, f n) j = ∑ n ∈ s, f n j := by
  have := map_sum (piLpProj W j) f s
  simpa using this

theorem contDiffOn_imaginaryTensor (hΓ : ContDiffOn ℝ ∞ Γ U) {sp : RealFourSpace → Fin 4 → ℍ} (hsp : ContDiffOn ℝ ∞ sp U) :
    ContDiffOn ℝ ∞ (Γ.imaginaryTensor sp) U := by
  refine contDiffOn_pi.2 fun i => ?_
  unfold Connection.imaginaryTensor
  have hs : ContDiffOn ℝ ∞ (fun x => sp x i) U := contDiffOn_pi.1 hsp i
  have hq : ∀ a b, ContDiffOn ℝ ∞ (fun x => imCoords (sp x i * imaginaryUnits b - imaginaryUnits b * sp x i) a) U := by
    intro a b
    simp_rw [QuaternionicConnectionTensor.imCoords_eq_inner]
    exact contDiffOn_const.inner ℝ ((hs.mul contDiffOn_const).sub (contDiffOn_const.mul hs))
  exact contDiffOn_piLpCLM fun a => ((contDiffOn_coeff hΓ i).clm_comp contDiffOn_const).add
    (ContDiffOn.sum fun b _ => (hq a b).smul contDiffOn_const)

def quaternionFormCurvature (e : Frame) (sp : RealFourSpace → Fin 4 → ℍ) (x : RealFourSpace) (i j : Fin 4) : ℍ :=
  e.directionalDeriv i (fun y => sp y j) x - e.directionalDeriv j (fun y => sp y i) x + (sp x i * sp x j - sp x j * sp x i) -
    ∑ m, e.structureCoeff i j m x • sp x m

theorem adjointActionCoord_commutator (p q : ℍ) (a c : Fin 3) :
    adjointActionCoord a c (p * q - q * p) = ∑ b, adjointActionCoord a b p * adjointActionCoord b c q - ∑ b, adjointActionCoord a b q * adjointActionCoord b c p := by
  simp only [adjointActionCoord_apply]; rw [imCoords_commutator_sub_eq_commutator_commutator]

theorem adjointActionCoord_sub_add_commutator_sub (X Y p q Z : ℍ) (a c : Fin 3) : adjointActionCoord a c (X - Y + (p * q - q * p) - Z) =
    adjointActionCoord a c X - adjointActionCoord a c Y + (∑ b, adjointActionCoord a b p * adjointActionCoord b c q - ∑ b, adjointActionCoord a b q * adjointActionCoord b c p) - adjointActionCoord a c Z := by
  rw [map_sub, map_add, map_sub, adjointActionCoord_commutator]

theorem curvature_imaginaryTensor (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) {sp : RealFourSpace → Fin 4 → ℍ}
    (hsp : ContDiffOn ℝ ∞ sp U) (hx : x ∈ U) (i j : Fin 4) (w : SelfDualTensor W) (a : Fin 3) :
    curvature e (Γ.imaginaryTensor sp) x i j w a = curvature e Γ x i j (w a) +
      ∑ b, imCoords (quaternionFormCurvature e sp x i j * imaginaryUnits b - imaginaryUnits b * quaternionFormCurvature e sp x i j) a • w b := by
  have hS := contDiffOn_imaginaryTensor hΓ hsp
  have dS : ∀ k, DifferentiableAt ℝ (fun y => Γ.imaginaryTensor sp y k) x := fun k =>
    he.differentiableAt (contDiffOn_coeff hS k) hx
  have dG : ∀ k, DifferentiableAt ℝ (fun y => Γ y k) x := fun k => he.differentiableAt (contDiffOn_coeff hΓ k) hx
  have dsp : ∀ k, DifferentiableAt ℝ (fun y => sp y k) x := fun k =>
    he.differentiableAt (contDiffOn_pi.1 hsp k) hx
  have hd : ∀ p q, e.directionalDeriv p (fun y => Γ.imaginaryTensor sp y q) x w a = e.directionalDeriv p (fun y => Γ y q) x (w a) +
      ∑ b, adjointActionCoord a b (e.directionalDeriv p (fun y => sp y q) x) • w b := by
    intro p q
    rw [directionalDeriv_clm_apply (dS q), Frame.directionalDeriv_piLp_apply ((dS q).clm_apply (differentiableAt_const w))]
    have hf : (fun y => Γ.imaginaryTensor sp y q w a) =
        fun y => Γ y q (w a) + ∑ b, adjointActionCoord a b (sp y q) • w b := by
      funext y; rw [QuaternionicConnectionTensor.imaginaryTensor_apply]; simp only [adjointActionCoord_apply]
    have dq : ∀ b, DifferentiableAt ℝ (fun y => adjointActionCoord a b (sp y q)) x := fun b =>
      (adjointActionCoord a b).differentiableAt.comp x (dsp q)
    rw [hf, Frame.directionalDeriv_add ((dG q).clm_apply (differentiableAt_const _))
      (DifferentiableAt.fun_sum fun b _ => (dq b).smul_const (w b)),
      Frame.directionalDeriv_sum _ (fun b _ => (dq b).smul_const (w b)), ← directionalDeriv_clm_apply (dG q)]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [directionalDeriv_smul_const (dq b), Frame.directionalDeriv_continuousLinearMap _ (dsp q)]
  have e1 : curvature e (Γ.imaginaryTensor sp) x i j w a = e.directionalDeriv i (fun y => Γ.imaginaryTensor sp y j) x w a -
      e.directionalDeriv j (fun y => Γ.imaginaryTensor sp y i) x w a +
      (Γ.imaginaryTensor sp x i (Γ.imaginaryTensor sp x j w) a - Γ.imaginaryTensor sp x j (Γ.imaginaryTensor sp x i w) a) -
      ∑ m, e.structureCoeff i j m x • Γ.imaginaryTensor sp x m w a := by
    simp [curvature, piLp_finset_sum_apply]
  have e2 : curvature e Γ x i j (w a) = e.directionalDeriv i (fun y => Γ y j) x (w a) - e.directionalDeriv j (fun y => Γ y i) x (w a) +
      (Γ x i (Γ x j (w a)) - Γ x j (Γ x i (w a))) - ∑ m, e.structureCoeff i j m x • Γ x m (w a) := by
    simp [curvature]
  rw [e1, e2, hd, hd]
  simp only [QuaternionicConnectionTensor.imaginaryTensor_apply, map_add, map_sum, map_smul, ← adjointActionCoord_apply]
  simp only [quaternionFormCurvature, adjointActionCoord_sub_add_commutator_sub, map_sum, map_smul, smul_eq_mul]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, piLp_finset_sum_apply]
  module

end SelfDualFormCurvature
end MonopoleEquations
