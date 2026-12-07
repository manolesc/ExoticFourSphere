import MonopoleEquations.GaugeRepresentations.QuarticCrossInvariantInnerIdentities
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace QuarticCrossInvariantAction

theorem bifundamentalDoubletSecondRep_groupAction_inr (g : GaugeAmbientAlgebra 2 2) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (a : Fin 2) :
    bifundamentalDoubletSecondRep.groupAction g v (.inr a) = ∑ b, v (.inr b) * (complexMulMatrix (g.2 1) a b • star (g.1 1)) := by
  show QuaternionInnerProductSpace.rightMatrixAction _ v (.inr a) = _
  simp [QuaternionInnerProductSpace.rightMatrixAction_apply, Fintype.sum_sum_type, blockDiagonal, doubletMatrix]

theorem bifundamentalDoubletSecondRep_groupAction_inl (g : GaugeAmbientAlgebra 2 2) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (i : BifundamentalIndex) :
    bifundamentalDoubletSecondRep.groupAction g v (.inl i) =
      (∑ b, complexMulMatrix (g.2 0) i.1 b • ∑ l, conjImMatrix (g.1 1) i.2 l • v (.inl (b, l))) * star (g.1 0) := by
  show QuaternionInnerProductSpace.rightMatrixAction _ v (.inl i) = _
  simp only [QuaternionInnerProductSpace.rightMatrixAction_apply, Fintype.sum_sum_type, blockDiagonal, bifundamentalMatrix, Finset.sum_const_zero, mul_zero, add_zero,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]

theorem re_sq_add_im_sq_of_norm_eq_one (z : ℂ) (h : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have := Complex.sq_norm z
  rw [h, Complex.normSq_apply] at this; nlinarith

theorem re_sq_add_imI_sq_add_imJ_sq_add_imK_sq_of_norm_eq_one (g : ℍ) (h : ‖g‖ = 1) : g.re ^ 2 + g.imI ^ 2 + g.imJ ^ 2 + g.imK ^ 2 = 1 := by
  rw [← quaternion_norm_sq_eq_coords, h]; norm_num

theorem bifundamentalCrossInner_groupAction_of_mem_unitary (g : GaugeAmbientAlgebra 2 2) (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (m : Fin 3) :
    bifundamentalCrossInner (fun i => bifundamentalDoubletSecondRep.groupAction g v (.inl i)) m = ∑ n, conjImMatrix (g.1 1) m n * bifundamentalCrossInner (fun i => v (.inl i)) n := by
  obtain ⟨h1, h2⟩ := (mem_unitary_iff g).1 hg
  simp_rw [bifundamentalDoubletSecondRep_groupAction_inl]
  rw [bifundamentalCrossInner_mul_right, norm_star, h1 0, one_pow, one_mul]
  rw [bifundamentalCrossInner_complexMulMatrix_sum (g.2 0) (fun i => ∑ l, conjImMatrix (g.1 1) i.2 l • v (.inl (i.1, l))), re_sq_add_im_sq_of_norm_eq_one _ (h2 0), one_mul]
  have := bifundamentalCrossInner_conjImMatrix_sum (g.1 1) (fun i => v (.inl i)) m
  simp only at this
  rw [this, re_sq_add_imI_sq_add_imJ_sq_add_imK_sq_of_norm_eq_one _ (h1 1), one_mul]

theorem doubletMomentSp_groupAction_of_mem_unitary (g : GaugeAmbientAlgebra 2 2) (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (j : Fin 3) :
    doubletMomentSp (fun b => bifundamentalDoubletSecondRep.groupAction g v (.inr b)) 0 j = ∑ l, conjImMatrix (g.1 1) j l * doubletMomentSp (fun b => v (.inr b)) 0 l := by
  obtain ⟨_, h2⟩ := (mem_unitary_iff g).1 hg
  simp_rw [bifundamentalDoubletSecondRep_groupAction_inr]
  rw [doubletMomentSp_mul_complexMulMatrix_smul_star, re_sq_add_im_sq_of_norm_eq_one _ (h2 1), one_mul]

theorem quarticCrossInvariant_groupAction (g : GaugeAmbientAlgebra 2 2) (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) :
    quarticCrossInvariant (bifundamentalDoubletSecondRep.groupAction g v) = quarticCrossInvariant v := by
  obtain ⟨h1, _⟩ := (mem_unitary_iff g).1 hg
  have o := QuaternionicActionDerivative.sum_conjImMatrix_mul_conjImMatrix_of_norm_eq_one (h1 1)
  unfold quarticCrossInvariant
  simp_rw [doubletMomentSp_groupAction_of_mem_unitary g hg, bifundamentalCrossInner_groupAction_of_mem_unitary g hg, Finset.sum_mul, Finset.mul_sum]
  calc ∑ j, ∑ l, ∑ n, conjImMatrix (g.1 1) j l * doubletMomentSp (fun b => v (.inr b)) 0 l * (conjImMatrix (g.1 1) j n * bifundamentalCrossInner (fun i => v (.inl i)) n)
      = ∑ l, ∑ n, (∑ j, conjImMatrix (g.1 1) j l * conjImMatrix (g.1 1) j n) * (doubletMomentSp (fun b => v (.inr b)) 0 l * bifundamentalCrossInner (fun i => v (.inl i)) n) := by
        simp only [Fin.sum_univ_three]; ring
    _ = _ := by simp only [o, Fin.sum_univ_three]; simp

theorem conjImMatrix_row_zero_of_imJ_imK_eq_zero (p : ℍ) (hJ : p.imJ = 0) (hK : p.imK = 0) :
    conjImMatrix p 0 0 = p.re ^ 2 + p.imI ^ 2 ∧ conjImMatrix p 0 1 = 0 ∧ conjImMatrix p 0 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [conjImMatrix, imCoords, imaginaryUnits, hJ, hK, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem conjImMatrix_row_zero_of_re_imI_eq_zero (p : ℍ) (hR : p.re = 0) (hI : p.imI = 0) :
    conjImMatrix p 0 0 = -(p.imJ ^ 2 + p.imK ^ 2) ∧ conjImMatrix p 0 1 = 0 ∧ conjImMatrix p 0 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [conjImMatrix, imCoords, imaginaryUnits, hR, hI, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem quarticCrossInvariant_quaternionMul (p : ℍ) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) :
    quarticCrossInvariant (bifundamentalDoubletSecondRep.quaternionMul p v) = ‖p‖ ^ 2 * ∑ j, (∑ l, conjImMatrix p 0 l * doubletMomentSp (fun b => v (.inr b)) l j) *
      bifundamentalCrossInner (fun i => v (.inl i)) j := by
  have e : ∀ i, bifundamentalDoubletSecondRep.quaternionMul p v i = p * v i := fun i => rfl
  unfold quarticCrossInvariant
  simp_rw [e, bifundamentalCrossInner_mul_left]
  have hx : ∀ j, doubletMomentSp (fun b => p * v (.inr b)) 0 j = ∑ l, conjImMatrix p 0 l * doubletMomentSp (fun b => v (.inr b)) l j := by
    intro j; simp only [doubletMomentSp, quaternionMomentMatrix_mul_left, ← Finset.sum_add_distrib, mul_add]
  simp_rw [hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem quarticCrossInvariant_quaternionMul_of_imJ_imK_eq_zero (p : ℍ) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (hp : ‖p‖ = 1) (hJ : p.imJ = 0) (hK : p.imK = 0) :
    quarticCrossInvariant (bifundamentalDoubletSecondRep.quaternionMul p v) = quarticCrossInvariant v := by
  obtain ⟨a0, a1, a2⟩ := conjImMatrix_row_zero_of_imJ_imK_eq_zero p hJ hK
  have n := re_sq_add_imI_sq_add_imJ_sq_add_imK_sq_of_norm_eq_one p hp
  rw [hJ, hK] at n
  rw [quarticCrossInvariant_quaternionMul, hp]
  unfold quarticCrossInvariant
  simp only [Fin.sum_univ_three, a0, a1, a2]
  rw [show p.re ^ 2 + p.imI ^ 2 = 1 by linarith]; ring

theorem quarticCrossInvariant_quaternionMul_eq_neg_of_re_imI_eq_zero (p : ℍ) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (hp : ‖p‖ = 1) (hR : p.re = 0) (hI : p.imI = 0) :
    quarticCrossInvariant (bifundamentalDoubletSecondRep.quaternionMul p v) = -quarticCrossInvariant v := by
  obtain ⟨a0, a1, a2⟩ := conjImMatrix_row_zero_of_re_imI_eq_zero p hR hI
  have n := re_sq_add_imI_sq_add_imJ_sq_add_imK_sq_of_norm_eq_one p hp
  rw [hR, hI] at n
  rw [quarticCrossInvariant_quaternionMul, hp]
  unfold quarticCrossInvariant
  simp only [Fin.sum_univ_three, a0, a1, a2]
  rw [show p.imJ ^ 2 + p.imK ^ 2 = 1 by linarith]; ring

theorem quaternionMomentMatrix_smul (c : ℝ) (x : ℍ) (k j : Fin 3) : quaternionMomentMatrix (c • x) k j = c ^ 2 * quaternionMomentMatrix x k j := by
  simp [quaternionMomentMatrix, smul_mul_assoc, mul_smul_comm, real_inner_smul_left, real_inner_smul_right, inner_neg_left]; ring

theorem bifundamentalCrossInner_smul (c : ℝ) (R : BifundamentalIndex → ℍ) (m : Fin 3) : bifundamentalCrossInner (fun i => c • R i) m = c ^ 2 * bifundamentalCrossInner R m := by
  simp only [bifundamentalCrossInner, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem quarticCrossInvariant_smul (c : ℝ) (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) : quarticCrossInvariant (c • v) = c ^ 4 * quarticCrossInvariant v := by
  have e : ∀ i, (c • v) i = c • v i := fun i => rfl
  unfold quarticCrossInvariant
  simp only [e, bifundamentalCrossInner_smul]
  have hx : ∀ j, doubletMomentSp (fun b => c • v (.inr b)) 0 j = c ^ 2 * doubletMomentSp (fun b => v (.inr b)) 0 j := by
    intro j; simp only [doubletMomentSp, quaternionMomentMatrix_smul]; ring
  simp only [hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem contDiff_quarticCrossInvariant : ContDiff ℝ ∞ quarticCrossInvariant := by
  unfold quarticCrossInvariant doubletMomentSp quaternionMomentMatrix bifundamentalCrossInner
  have hp : ∀ i, ContDiff ℝ ∞ fun v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2) => v i := fun i =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : BifundamentalIndex ⊕ Fin 2 => ℍ) i).contDiff
  refine ContDiff.sum fun j _ => ContDiff.mul ?_ ?_
  · exact ((contDiff_const.mul ((hp _).mul contDiff_const).neg).inner ℝ (hp _)).add
      ((contDiff_const.mul ((hp _).mul contDiff_const).neg).inner ℝ (hp _))
  · exact ContDiff.sum fun k _ => ContDiff.sum fun l _ => contDiff_const.mul
      (((hp _).inner ℝ (hp _)).sub ((hp _).inner ℝ (hp _)))

end QuarticCrossInvariantAction
end MonopoleEquations
