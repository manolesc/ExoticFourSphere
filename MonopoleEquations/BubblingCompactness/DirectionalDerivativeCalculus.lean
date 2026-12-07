import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeTransformCovariance
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
  [NormedSpace ℝ B] {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace}

theorem contDiffOn_basisVector (he : e.IsSmoothOn U) (i : Fin 4) : ContDiffOn ℝ ∞ (e.basisVector i) U :=
  he.contDiffOn.clm_apply contDiffOn_const

theorem contDiffOn_directionalDeriv (he : e.IsSmoothOn U) (i : Fin 4) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (e.directionalDeriv i f) U :=
  (hf.fderiv_of_isOpen he.isOpen (by simp)).clm_apply (contDiffOn_basisVector he i)

theorem differentiableAt_of_contDiffOn_of_isOpen (hU : IsOpen U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

theorem directionalDeriv_congr_of_eqOn (hU : IsOpen U) (hx : x ∈ U) {f g : RealFourSpace → A} (h : EqOn f g U) (i : Fin 4) :
    e.directionalDeriv i f x = e.directionalDeriv i g x := by
  simp only [Frame.directionalDeriv]
  rw [(Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h).fderiv_eq]

theorem directionalDeriv_const (a : A) (i : Fin 4) : e.directionalDeriv i (fun _ => a) x = 0 := by
  simp [Frame.directionalDeriv]

theorem directionalDeriv_continuousLinearMap (L : A →L[ℝ] B) {f : RealFourSpace → A} (hf : DifferentiableAt ℝ f x) (i : Fin 4) :
    e.directionalDeriv i (fun y => L (f y)) x = L (e.directionalDeriv i f x) := by
  simp only [Frame.directionalDeriv]
  rw [show (fun y => L (f y)) = L ∘ f from rfl, (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  rfl

theorem directionalDeriv_sub {f g : RealFourSpace → A} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin 4) : e.directionalDeriv i (fun y => f y - g y) x = e.directionalDeriv i f x - e.directionalDeriv i g x := by
  simp only [Frame.directionalDeriv]; rw [fderiv_fun_sub hf hg]; rfl

theorem directionalDeriv_mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f g : RealFourSpace → R}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 4) :
    e.directionalDeriv i (fun y => f y * g y) x = e.directionalDeriv i f x * g x + f x * e.directionalDeriv i g x := by
  simp only [Frame.directionalDeriv]
  rw [(hf.hasFDerivAt.fun_mul' hg.hasFDerivAt).fderiv]
  simp [add_comm]

theorem directionalDeriv_continuousLinearMap_apply {L : RealFourSpace → (A →L[ℝ] B)} {f : RealFourSpace → A} (hL : DifferentiableAt ℝ L x)
    (hf : DifferentiableAt ℝ f x) (i : Fin 4) :
    e.directionalDeriv i (fun y => L y (f y)) x = e.directionalDeriv i L x (f x) + L x (e.directionalDeriv i f x) := by
  simp only [Frame.directionalDeriv]
  rw [fderiv_clm_apply hL hf]
  simp [add_comm]

theorem directionalDeriv_directionalDeriv (he : e.IsSmoothOn U) {v : RealFourSpace → A} (hv : ContDiffOn ℝ ∞ v U) (hx : x ∈ U) (i j : Fin 4) :
    e.directionalDeriv i (e.directionalDeriv j v) x = fderiv ℝ (fderiv ℝ v) x (e.basisVector i x) (e.basisVector j x) +
      fderiv ℝ v x (fderiv ℝ (e.basisVector j) x (e.basisVector i x)) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ v) x :=
    differentiableAt_of_contDiffOn_of_isOpen he.isOpen (hv.fderiv_of_isOpen he.isOpen (by simp)) hx
  have h2 : DifferentiableAt ℝ (e.basisVector j) x := differentiableAt_of_contDiffOn_of_isOpen he.isOpen (contDiffOn_basisVector he j) hx
  change fderiv ℝ (fun y => fderiv ℝ v y (e.basisVector j y)) x (e.basisVector i x) = _
  rw [fderiv_clm_apply h1 h2]
  simp [add_comm]

theorem sum_coframe_smul_basisVector (he : e.IsSmoothOn U) (hx : x ∈ U) (v : RealFourSpace) :
    ∑ k, e.coframe x v k • e.basisVector k x = v := by
  have hw : ∀ w : RealFourSpace, ∑ k, w k • EuclideanSpace.single k (1 : ℝ) = w := by
    intro w; ext m; simp [Pi.single_apply, mul_ite]
  calc ∑ k, e.coframe x v k • e.basisVector k x = e x (∑ k, e.coframe x v k • EuclideanSpace.single k (1 : ℝ)) := by
        simp [Frame.basisVector, map_sum, map_smul]
    _ = v := by rw [hw]; exact (he.isInvertible x hx).self_apply_inverse v

theorem fderiv_basisVector_sub_eq_sum_structureCoeff (he : e.IsSmoothOn U) {u : RealFourSpace → A} (hx : x ∈ U) (i j : Fin 4) :
    fderiv ℝ u x (fderiv ℝ (e.basisVector j) x (e.basisVector i x)) - fderiv ℝ u x (fderiv ℝ (e.basisVector i) x (e.basisVector j x)) =
      ∑ k, e.structureCoeff i j k x • e.directionalDeriv k u x := by
  rw [← map_sub]
  have h := sum_coframe_smul_basisVector he hx (VectorField.lieBracket ℝ (e.basisVector i) (e.basisVector j) x)
  simp only [VectorField.lieBracket] at h
  conv_lhs => rw [← h]
  simp [Frame.structureCoeff, Frame.directionalDeriv, VectorField.lieBracket, map_sum, map_smul]

theorem directionalDeriv_sub_swap_eq_sum_structureCoeff (he : e.IsSmoothOn U) {v : RealFourSpace → A} (hv : ContDiffOn ℝ ∞ v U) (hx : x ∈ U)
    (i j : Fin 4) : e.directionalDeriv i (e.directionalDeriv j v) x - e.directionalDeriv j (e.directionalDeriv i v) x = ∑ k, e.structureCoeff i j k x • e.directionalDeriv k v x := by
  have hsym : fderiv ℝ (fderiv ℝ v) x (e.basisVector i x) (e.basisVector j x) =
      fderiv ℝ (fderiv ℝ v) x (e.basisVector j x) (e.basisVector i x) :=
    (hv.contDiffAt (he.isOpen.mem_nhds hx)).isSymmSndFDerivAt
      (by simp; exact WithTop.coe_le_coe.mpr le_top) _ _
  rw [directionalDeriv_directionalDeriv he hv hx i j, directionalDeriv_directionalDeriv he hv hx j i, hsym, ← fderiv_basisVector_sub_eq_sum_structureCoeff (u := v) he hx i j]
  abel

theorem curvature_mul_eq_mul_curvature_of_relations {R : Type} [Ring R] (G ai aj bi bj dGi dGj daij daji dbij dbji ddij ddji Sb Sa SdG : R)
    (E1 : dbij * G + bj * dGi = dGi * aj + G * daij - ddij)
    (E2 : dbji * G + bi * dGj = dGj * ai + G * daji - ddji)
    (E3 : bi * G = G * ai - dGi) (E4 : bj * G = G * aj - dGj)
    (E5 : ddij - ddji = SdG) (E6 : Sb * G = G * Sa - SdG) :
    (dbij - dbji + (bi * bj - bj * bi) - Sb) * G = G * (daij - daji + (ai * aj - aj * ai) - Sa) := by
  have h1 : dbij * G = dGi * aj + G * daij - ddij - bj * dGi := eq_sub_of_add_eq E1
  have h2 : dbji * G = dGj * ai + G * daji - ddji - bi * dGj := eq_sub_of_add_eq E2
  have h3 : bi * bj * G = (G * ai - dGi) * aj - bi * dGj := by
    rw [mul_assoc, E4, mul_sub, ← mul_assoc, E3]
  have h4 : bj * bi * G = (G * aj - dGj) * ai - bj * dGi := by
    rw [mul_assoc, E3, mul_sub, ← mul_assoc, E4]
  have h5 : ddij = SdG + ddji := by rw [← E5]; abel
  calc (dbij - dbji + (bi * bj - bj * bi) - Sb) * G
      = dbij * G - dbji * G + (bi * bj * G - bj * bi * G) - Sb * G := by noncomm_ring
    _ = _ := by rw [h1, h2, h3, h4, E6, h5]; noncomm_ring

end GaugeTransformCovariance
end MonopoleEquations
