import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.ConnectionsAndCurvature.CurvatureIdentities
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TensorConnectionCurvature

section
variable {A A' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
  [NormedSpace ℝ A'] {e : Frame} {x : RealFourSpace}

theorem directionalDeriv_apply {L : RealFourSpace → (A →L[ℝ] A')} (hL : DifferentiableAt ℝ L x) (i : Fin 4) (v : A) :
    e.directionalDeriv i L x v = e.directionalDeriv i (fun y => L y v) x := by
  have h := Frame.directionalDeriv_clm_apply (e := e) (i := i) hL (differentiableAt_const v)
  simp only [Frame.directionalDeriv_const, map_zero, add_zero] at h
  exact h.symm

theorem directionalDeriv_smul_const {φ : RealFourSpace → ℝ} (hφ : DifferentiableAt ℝ φ x) (i : Fin 4) (v : A) :
    e.directionalDeriv i (fun y => φ y • v) x = e.directionalDeriv i φ x • v := by
  have h := Frame.directionalDeriv_smul (e := e) (i := i) hφ (differentiableAt_const v)
  simpa using h
end

theorem piLp_sum_apply {ι κ : Type} [Fintype ι] {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (s : Finset κ) (f : κ → PiLp 2 (fun _ : ι => W)) (j : ι) :
    (∑ n ∈ s, f n) j = ∑ n ∈ s, f n j := by
  have := map_sum (piLpProj W j) f s
  simpa using this

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
  {x : RealFourSpace} {Γ : Connection W}

def curvatureOfConnectionCoeff (e : Frame) (x : RealFourSpace) (i j k m : Fin 4) : ℝ :=
  e.directionalDeriv i (e.connectionCoeff j k m) x - e.directionalDeriv j (e.connectionCoeff i k m) x +
    ∑ l, (e.connectionCoeff j k l x * e.connectionCoeff i l m x - e.connectionCoeff i k l x * e.connectionCoeff j l m x) -
    ∑ n, e.structureCoeff i j n x * e.connectionCoeff n k m x

theorem differentiableAt_connection_apply (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hx : x ∈ U) (j : Fin 4) :
    DifferentiableAt ℝ (fun y => Γ y j) x := he.differentiableAt (contDiffOn_coeff hΓ j) hx
theorem differentiableAt_connectionCoeff (he : e.IsSmoothOn U) (hx : x ∈ U) (j k m : Fin 4) :
    DifferentiableAt ℝ (e.connectionCoeff j k m) x := he.differentiableAt (he.contDiffOn_connectionCoeff j k m) hx
theorem differentiableAt_cotangentTensor (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hx : x ∈ U) (j : Fin 4) :
    DifferentiableAt ℝ (fun y => Γ.cotangentTensor e y j) x := he.differentiableAt (contDiffOn_coeff (contDiffOn_cotangentTensor he hΓ) j) hx

theorem directionalDeriv_cotangentTensor_apply (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hx : x ∈ U) (i j : Fin 4)
    (w : CotangentTensor W) (k : Fin 4) : e.directionalDeriv i (fun y => Γ.cotangentTensor e y j) x w k =
      e.directionalDeriv i (fun y => Γ y j) x (w k) - ∑ l, e.directionalDeriv i (e.connectionCoeff j k l) x • w l := by
  rw [directionalDeriv_apply (differentiableAt_cotangentTensor he hΓ hx j), Frame.directionalDeriv_piLp_apply ((differentiableAt_cotangentTensor he hΓ hx j).clm_apply (differentiableAt_const w))]
  simp only [Connection.cotangentTensor_apply]
  rw [Frame.directionalDeriv_sub ((differentiableAt_connection_apply he hΓ hx j).clm_apply (differentiableAt_const _))
    (DifferentiableAt.fun_sum fun l _ => (differentiableAt_connectionCoeff he hx j k l).smul_const (w l)),
    Frame.directionalDeriv_sum _ (fun l _ => (differentiableAt_connectionCoeff he hx j k l).smul_const (w l)), ← directionalDeriv_apply (differentiableAt_connection_apply he hΓ hx j)]
  congr 1
  exact Finset.sum_congr rfl fun l _ => directionalDeriv_smul_const (differentiableAt_connectionCoeff he hx j k l) i (w l)

theorem cotangentTensor_comp_cotangentTensor_apply (p q : Fin 4) (w : CotangentTensor W) (k : Fin 4) :
    Γ.cotangentTensor e x p (Γ.cotangentTensor e x q w) k = Γ x p (Γ x q (w k)) - ∑ m, e.connectionCoeff q k m x • Γ x p (w m) -
      ∑ l, e.connectionCoeff p k l x • Γ x q (w l) + ∑ m, (∑ l, e.connectionCoeff p k l x * e.connectionCoeff q l m x) • w m := by
  simp only [Connection.cotangentTensor_apply, map_sub, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm (f := fun m l => (e.connectionCoeff p k l x * e.connectionCoeff q l m x) • w m)]
  abel

theorem sum_structureCoeff_smul_cotangentTensor_apply (i j : Fin 4) (w : CotangentTensor W) (k : Fin 4) :
    ∑ n, e.structureCoeff i j n x • Γ.cotangentTensor e x n w k = ∑ n, e.structureCoeff i j n x • Γ x n (w k) -
      ∑ m, (∑ n, e.structureCoeff i j n x * e.connectionCoeff n k m x) • w m := by
  simp only [Connection.cotangentTensor_apply, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul,
    Finset.sum_smul]
  rw [Finset.sum_comm (f := fun m n => (e.structureCoeff i j n x * e.connectionCoeff n k m x) • w m)]

theorem curvature_apply {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (Γ : Connection W)
    (i j : Fin 4) (v : W) : curvature e Γ x i j v = e.directionalDeriv i (fun y => Γ y j) x v -
      e.directionalDeriv j (fun y => Γ y i) x v + (Γ x i (Γ x j v) - Γ x j (Γ x i v)) -
      ∑ n, e.structureCoeff i j n x • Γ x n v := by
  simp [curvature]

theorem curvature_cotangentTensor_apply (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hx : x ∈ U) (i j : Fin 4)
    (w : CotangentTensor W) (k : Fin 4) :
    curvature e (Γ.cotangentTensor e) x i j w k = curvature e Γ x i j (w k) - ∑ m, curvatureOfConnectionCoeff e x i j k m • w m := by
  rw [curvature_apply, curvature_apply]
  simp only [PiLp.sub_apply, PiLp.add_apply, piLp_sum_apply, PiLp.smul_apply]
  rw [directionalDeriv_cotangentTensor_apply he hΓ hx, directionalDeriv_cotangentTensor_apply he hΓ hx, cotangentTensor_comp_cotangentTensor_apply, cotangentTensor_comp_cotangentTensor_apply, sum_structureCoeff_smul_cotangentTensor_apply]
  simp only [curvatureOfConnectionCoeff, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  abel

end TensorConnectionCurvature
end MonopoleEquations
