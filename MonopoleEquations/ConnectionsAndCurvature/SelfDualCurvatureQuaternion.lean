import MonopoleEquations.ConnectionsAndCurvature.QuaternionMultiplicationTwoForms
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ParallelComplexStructureCurvature

open ConnectionCurvatureIdentities

def reCLM : ℍ →L[ℝ] ℝ := innerSL ℝ 1
def imICLM : ℍ →L[ℝ] ℝ := innerSL ℝ (imaginaryUnits 0)
def imJCLM : ℍ →L[ℝ] ℝ := innerSL ℝ (imaginaryUnits 1)
def imKCLM : ℍ →L[ℝ] ℝ := innerSL ℝ (imaginaryUnits 2)
@[simp] theorem reCLM_apply (p : ℍ) : reCLM p = p.re := by simp [reCLM, quaternion_inner_eq_coords]
@[simp] theorem imICLM_apply (p : ℍ) : imICLM p = p.imI := by simp [imICLM, quaternion_inner_eq_coords, imaginaryUnits]
@[simp] theorem imJCLM_apply (p : ℍ) : imJCLM p = p.imJ := by simp [imJCLM, quaternion_inner_eq_coords, imaginaryUnits]
@[simp] theorem imKCLM_apply (p : ℍ) : imKCLM p = p.imK := by simp [imKCLM, quaternion_inner_eq_coords, imaginaryUnits]
def projImI : ℍ →L[ℝ] ℍ := imICLM.smulRight (imaginaryUnits 0)
@[simp] theorem projImI_apply (p : ℍ) : projImI p = p.imI • imaginaryUnits 0 := by simp [projImI]

theorem selfDualConnectionForm_re (e : Frame) (y : RealFourSpace) (j : Fin 4) : (e.selfDualConnectionForm y j).re = 0 := by
  have h := congrArg (fun p : ℍ => p.re) (e.star_selfDualConnectionForm y j)
  simp at h
  linarith

theorem selfDualConnectionForm_eq_projImI {e : Frame} {U : Set RealFourSpace} (hK : e.HasParallelComplexStructureOn U) {y : RealFourSpace} (hy : y ∈ U) (j : Fin 4) :
    e.selfDualConnectionForm y j = projImI (e.selfDualConnectionForm y j) := by
  obtain ⟨h1, h2⟩ := hK y hy j
  ext <;> simp [imaginaryUnits, selfDualConnectionForm_re, h1, h2]

theorem contDiffOn_selfDualConnectionForm {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (j : Fin 4) :
    ContDiffOn ℝ ∞ (fun y => e.selfDualConnectionForm y j) U := contDiffOn_pi.1 he.contDiffOn_selfDualConnectionForm j

theorem directionalDeriv_selfDualConnectionForm_re_imJ_imK {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (hK : e.HasParallelComplexStructureOn U) {x : RealFourSpace}
    (hx : x ∈ U) (i j : Fin 4) : (e.directionalDeriv i (fun y => e.selfDualConnectionForm y j) x).re = 0 ∧
      (e.directionalDeriv i (fun y => e.selfDualConnectionForm y j) x).imJ = 0 ∧ (e.directionalDeriv i (fun y => e.selfDualConnectionForm y j) x).imK = 0 := by
  have hev : (fun y => e.selfDualConnectionForm y j) =ᶠ[𝓝 x] fun y => projImI (e.selfDualConnectionForm y j) :=
    Filter.eventually_of_mem (he.isOpen.mem_nhds hx) fun y hy => selfDualConnectionForm_eq_projImI hK hy j
  have hd : DifferentiableAt ℝ (fun y => e.selfDualConnectionForm y j) x := he.differentiableAt (contDiffOn_selfDualConnectionForm he j) hx
  rw [Frame.directionalDeriv_congr hev, Frame.directionalDeriv_continuousLinearMap projImI hd]
  simp [imaginaryUnits]

def selfDualConnectionImIVector (e : Frame) (y : RealFourSpace) : RealFourSpace := WithLp.toLp 2 fun i => (e.selfDualConnectionForm y i).imI

theorem contDiffOn_selfDualConnectionImIVector {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) : ContDiffOn ℝ ∞ (selfDualConnectionImIVector e) U := by
  unfold selfDualConnectionImIVector
  exact contDiffOn_toLp fun j => by
    exact (imICLM.contDiff.comp_contDiffOn (contDiffOn_selfDualConnectionForm he j)).congr fun y _ => by simp

theorem selfDualCurvatureQuaternion_im_eq [Fact CurvatureOfInducedConnections] {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (hK : e.HasParallelComplexStructureOn U)
    {x : RealFourSpace} (hx : x ∈ U) (i j : Fin 4) :
    (e.selfDualCurvatureQuaternion x i j).imJ = 0 ∧ (e.selfDualCurvatureQuaternion x i j).imK = 0 ∧ (e.selfDualCurvatureQuaternion x i j).imI =
      antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => WithLp.toLp 2 fun i => (e.selfDualConnectionForm y i).imI) x) i j := by
  rw [← curvature_selfDualConnectionForm (Fact.out) he hx i j]
  have hs : ∀ k, (e.selfDualConnectionForm x k).re = 0 ∧ (e.selfDualConnectionForm x k).imJ = 0 ∧ (e.selfDualConnectionForm x k).imK = 0 :=
    fun k => ⟨selfDualConnectionForm_re e x k, hK x hx k⟩
  obtain ⟨a0, a1, a2⟩ := hs 0
  obtain ⟨b0, b1, b2⟩ := hs 1
  obtain ⟨c0, c1, c2⟩ := hs 2
  obtain ⟨d0, d1, d2⟩ := hs 3
  obtain ⟨-, p1, p2⟩ := directionalDeriv_selfDualConnectionForm_re_imJ_imK he hK hx i j
  obtain ⟨-, q1, q2⟩ := directionalDeriv_selfDualConnectionForm_re_imJ_imK he hK hx j i
  have hsi := hs i
  have hsj := hs j
  refine ⟨?_, ?_, ?_⟩
  · simp [Fin.sum_univ_four, Quaternion.imJ_mul, p1, q1, a1, b1, c1, d1, hsi, hsj]
  · simp [Fin.sum_univ_four, Quaternion.imK_mul, p2, q2, a2, b2, c2, d2, hsi, hsj]
  · have hd : DifferentiableAt ℝ (selfDualConnectionImIVector e) x := he.differentiableAt (contDiffOn_selfDualConnectionImIVector he) hx
    have hdc : ∀ m n, e.directionalDeriv m (fun y => (e.selfDualConnectionForm y n).imI) x = (e.directionalDeriv m (fun y => e.selfDualConnectionForm y n) x).imI :=
      fun m n => by
        rw [← imICLM_apply, ← Frame.directionalDeriv_continuousLinearMap imICLM (he.differentiableAt (contDiffOn_selfDualConnectionForm he n) hx)]
        simp
    show _ = antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (selfDualConnectionImIVector e) x) i j
    rw [antisymmetrize_apply, covariantDeriv_apply, covariantDeriv_apply, covariantDerivAlong_cotangentTensor_apply hd, covariantDerivAlong_cotangentTensor_apply hd]
    simp only [covariantDerivAlong, selfDualConnectionImIVector, PiLp.toLp_apply, hdc]
    simp only [Pi.zero_apply, zero_apply, add_zero]
    simp only [← Frame.connectionCoeff_sub_swap]
    simp [Fin.sum_univ_four, Quaternion.imI_mul, hsi, hsj]
    ring

theorem selfDualCurvatureQuaternion_eq_curvatureTensor [Fact CurvatureTensorSymmetries] {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U)
    (i j : Fin 4) :
    (e.selfDualCurvatureQuaternion x i j).re = 0 ∧ (e.selfDualCurvatureQuaternion x i j).imI = (e.curvatureTensor x i j 0 1 + e.curvatureTensor x i j 2 3) / 2 ∧
    (e.selfDualCurvatureQuaternion x i j).imJ = (e.curvatureTensor x i j 0 2 + e.curvatureTensor x i j 3 1) / 2 ∧
    (e.selfDualCurvatureQuaternion x i j).imK = (e.curvatureTensor x i j 0 3 + e.curvatureTensor x i j 1 2) / 2 := by
  rw [selfDualCurvatureQuaternion_eq]
  exact twoFormToQuaternionLeft_eq_of_antisymm _ fun k l => (Fact.out : CurvatureTensorSymmetries).curvatureTensor_antisymm_last_pair he x hx i j k l

theorem curvatureSelfDualBlock_eq_ite [Fact CurvatureOfInducedConnections] [Fact CurvatureTensorSymmetries] {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U)
    (hK : e.HasParallelComplexStructureOn U) {x : RealFourSpace} (hx : x ∈ U) :
    ∀ a b, e.curvatureSelfDualBlock x a b = if a = 0 ∧ b = 0 then -e.scalarCurvature x / 2 else 0 := by
  have hR := (Fact.out : CurvatureTensorSymmetries)
  have hJ : ∀ i j, e.curvatureTensor x i j 0 2 + e.curvatureTensor x i j 3 1 = 0 := fun i j => by
    have h1 := (selfDualCurvatureQuaternion_im_eq he hK hx i j).1
    have h2 := (selfDualCurvatureQuaternion_eq_curvatureTensor he hx i j).2.2.1
    linarith
  have hK' : ∀ i j, e.curvatureTensor x i j 0 3 + e.curvatureTensor x i j 1 2 = 0 := fun i j => by
    have h1 := (selfDualCurvatureQuaternion_im_eq he hK hx i j).2.1
    have h2 := (selfDualCurvatureQuaternion_eq_curvatureTensor he hx i j).2.2.2
    linarith
  have c01 : e.curvatureSelfDualBlock x 0 1 = 0 := by
    simp [Frame.curvatureSelfDualBlock, Frame.curvatureAsTensor, selfDualComponents]; linarith [hJ 0 1, hJ 2 3]
  have c02 : e.curvatureSelfDualBlock x 0 2 = 0 := by
    simp [Frame.curvatureSelfDualBlock, Frame.curvatureAsTensor, selfDualComponents]; linarith [hK' 0 1, hK' 2 3]
  have c11 : e.curvatureSelfDualBlock x 1 1 = 0 := by
    simp [Frame.curvatureSelfDualBlock, Frame.curvatureAsTensor, selfDualComponents]; linarith [hJ 0 2, hJ 3 1]
  have c12 : e.curvatureSelfDualBlock x 1 2 = 0 := by
    simp [Frame.curvatureSelfDualBlock, Frame.curvatureAsTensor, selfDualComponents]; linarith [hK' 0 2, hK' 3 1]
  have c21 : e.curvatureSelfDualBlock x 2 1 = 0 := by
    simp [Frame.curvatureSelfDualBlock, Frame.curvatureAsTensor, selfDualComponents]; linarith [hJ 0 3, hJ 1 2]
  have c22 : e.curvatureSelfDualBlock x 2 2 = 0 := by
    simp [Frame.curvatureSelfDualBlock, Frame.curvatureAsTensor, selfDualComponents]; linarith [hK' 0 3, hK' 1 2]
  have c10 : e.curvatureSelfDualBlock x 1 0 = 0 := by rw [hR.curvatureSelfDualBlock_symm he x hx]; exact c01
  have c20 : e.curvatureSelfDualBlock x 2 0 = 0 := by rw [hR.curvatureSelfDualBlock_symm he x hx]; exact c02
  have tr := hR.sum_curvatureSelfDualBlock_diag he x hx
  rw [Fin.sum_univ_three] at tr
  have c00 : e.curvatureSelfDualBlock x 0 0 = -e.scalarCurvature x / 2 := by linarith
  intro a b
  fin_cases a <;> fin_cases b <;> simp [c00, c01, c02, c10, c11, c12, c20, c21, c22]

theorem selfDualCurvatureQuaternion_add_eq [Fact CurvatureOfInducedConnections] [Fact CurvatureTensorSymmetries] {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U)
    (hK : e.HasParallelComplexStructureOn U) {x : RealFourSpace} (hx : x ∈ U) :
    e.selfDualCurvatureQuaternion x 0 1 + e.selfDualCurvatureQuaternion x 2 3 = (-e.scalarCurvature x / 4) • imaginaryUnits 0 ∧ e.selfDualCurvatureQuaternion x 0 2 + e.selfDualCurvatureQuaternion x 3 1 = 0 ∧
      e.selfDualCurvatureQuaternion x 0 3 + e.selfDualCurvatureQuaternion x 1 2 = 0 := by
  have rv := curvatureSelfDualBlock_eq_ite he hK hx
  have r00 := rv 0 0
  have r10 := rv 1 0
  have r20 := rv 2 0
  simp [Frame.curvatureSelfDualBlock, Frame.curvatureAsTensor, selfDualComponents] at r00 r10 r20
  have i01 := selfDualCurvatureQuaternion_im_eq he hK hx 0 1
  have i23 := selfDualCurvatureQuaternion_im_eq he hK hx 2 3
  have i02 := selfDualCurvatureQuaternion_im_eq he hK hx 0 2
  have i31 := selfDualCurvatureQuaternion_im_eq he hK hx 3 1
  have i03 := selfDualCurvatureQuaternion_im_eq he hK hx 0 3
  have i12 := selfDualCurvatureQuaternion_im_eq he hK hx 1 2
  have k01 := selfDualCurvatureQuaternion_eq_curvatureTensor he hx 0 1
  have k23 := selfDualCurvatureQuaternion_eq_curvatureTensor he hx 2 3
  have k02 := selfDualCurvatureQuaternion_eq_curvatureTensor he hx 0 2
  have k31 := selfDualCurvatureQuaternion_eq_curvatureTensor he hx 3 1
  have k03 := selfDualCurvatureQuaternion_eq_curvatureTensor he hx 0 3
  have k12 := selfDualCurvatureQuaternion_eq_curvatureTensor he hx 1 2
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [imaginaryUnits, i01.1, i01.2.1, i23.1, i23.2.1, i02.1, i02.2.1, i31.1,
    i31.2.1, i03.1, i03.2.1, i12.1, i12.2.1, k01.1, k23.1, k02.1, k31.1, k03.1, k12.1,
    k01.2.1, k23.2.1, k02.2.1, k31.2.1, k03.2.1, k12.2.1] <;> linarith

end ParallelComplexStructureCurvature
end MonopoleEquations
