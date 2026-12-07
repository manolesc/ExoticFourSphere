import MonopoleEquations.RoundFourSphere.ParallelTransportStatements
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace InvariantAntiSelfDualPotential
variable {r s : ℕ}

def toQuaternion (y : RealFourSpace) : ℍ := quaternionMk (y 0) (y 1) (y 2) (y 3)

theorem leftRightMulCLM_apply_eq_quaternionCoords (p q : ℍ) (y : RealFourSpace) (m : Fin 4) :
    leftRightMulCLM p q y m = quaternionCoords (p * toQuaternion y * star q) m := by
  simp only [leftRightMulCLM, piLpCLM_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, piLpProj_apply, smul_eq_mul, leftRightMulMatrix, Fin.sum_univ_four]
  fin_cases m <;> simp [quaternionCoords, quaternionBasis, toQuaternion, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> ring

theorem leftRightMulCLM_one_one_apply (y : RealFourSpace) : leftRightMulCLM 1 1 y = y := by
  ext m
  rw [leftRightMulCLM_apply_eq_quaternionCoords, star_one, mul_one, one_mul]
  fin_cases m <;> rfl

theorem toQuaternion_leftRightMulCLM (p q : ℍ) (y : RealFourSpace) : toQuaternion (leftRightMulCLM p q y) = p * toQuaternion y * star q := by
  have h := leftRightMulCLM_apply_eq_quaternionCoords p q y
  ext
  · simpa [toQuaternion, quaternionCoords] using h 0
  · simpa [toQuaternion, quaternionCoords] using h 1
  · simpa [toQuaternion, quaternionCoords] using h 2
  · simpa [toQuaternion, quaternionCoords] using h 3

theorem eq_of_toQuaternion_eq {y y' : RealFourSpace} (h : toQuaternion y = toQuaternion y') : y = y' := by
  ext m
  have h0 := congrArg (fun q : ℍ => q.re) h; have h1 := congrArg (fun q : ℍ => q.imI) h
  have h2 := congrArg (fun q : ℍ => q.imJ) h; have h3 := congrArg (fun q : ℍ => q.imK) h
  simp only [toQuaternion, quaternionMk_re, quaternionMk_imI, quaternionMk_imJ, quaternionMk_imK] at h0 h1 h2 h3
  fin_cases m <;> assumption

theorem normSq_toQuaternion (y : RealFourSpace) : Quaternion.normSq (toQuaternion y) = ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [Quaternion.normSq_def']
  simp [toQuaternion, Fin.sum_univ_four]

theorem norm_leftRightMulCLM_one (p : ℍ) (y : RealFourSpace) : ‖leftRightMulCLM p 1 y‖ = ‖p‖ * ‖y‖ := by
  have h2 : ‖leftRightMulCLM p 1 y‖ ^ 2 = (‖p‖ * ‖y‖) ^ 2 := by
    rw [← normSq_toQuaternion, toQuaternion_leftRightMulCLM, star_one, mul_one, map_mul, normSq_toQuaternion,
      Quaternion.normSq_eq_norm_mul_self]; ring
  have h3 : 0 ≤ ‖p‖ * ‖y‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg (leftRightMulCLM p 1 y), sq_nonneg (‖leftRightMulCLM p 1 y‖ - ‖p‖ * ‖y‖),
    sq_nonneg (‖leftRightMulCLM p 1 y‖ + ‖p‖ * ‖y‖)]

theorem leftRightMulCLM_one_ne_zero (h : ℍ) (hh : h ≠ 0) (y : RealFourSpace) (hy : y ≠ 0) : leftRightMulCLM h 1 y ≠ 0 := by
  intro h0
  have := congrArg toQuaternion h0
  rw [toQuaternion_leftRightMulCLM, star_one, mul_one] at this
  have hq : toQuaternion (0 : RealFourSpace) = 0 := by ext <;> simp [toQuaternion, quaternionMk]
  rw [hq, mul_eq_zero] at this
  rcases this with h1 | h1
  · exact hh h1
  · exact hy (eq_of_toQuaternion_eq (h1.trans hq.symm))

def mulRightCLM (v : RealFourSpace) : ℍ →L[ℝ] RealFourSpace := LinearMap.toContinuousLinearMap
  { toFun := fun p => leftRightMulCLM p 1 v
    map_add' := fun p p' => by
      ext m
      simp only [PiLp.add_apply, leftRightMulCLM_apply_eq_quaternionCoords, add_mul]
      fin_cases m <;> simp [quaternionCoords]
    map_smul' := fun c p => by
      ext m
      simp only [PiLp.smul_apply, leftRightMulCLM_apply_eq_quaternionCoords, smul_mul_assoc, RingHom.id_apply]
      fin_cases m <;> simp [quaternionCoords] }

@[simp] theorem mulRightCLM_apply (v : RealFourSpace) (p : ℍ) : mulRightCLM v p = leftRightMulCLM p 1 v := rfl

def antiSelfDualSkewMatrix (a b c : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, a, b, c], ![-a, 0, -c, b], ![-b, c, 0, -a], ![-c, -b, a, 0]]

theorem eq_antiSelfDualSkewMatrix (F : Fin 4 → Fin 4 → ℝ) (hs : ∀ i j, F j i = -F i j) (h1 : F 0 1 + F 2 3 = 0)
    (h2 : F 0 2 + F 3 1 = 0) (h3 : F 0 3 + F 1 2 = 0) : F = antiSelfDualSkewMatrix (F 0 1) (F 0 2) (F 0 3) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [antiSelfDualSkewMatrix] <;>
    linarith [hs 0 0, hs 1 1, hs 2 2, hs 3 3, hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3]

theorem sum_quaternionCoords_mul_quaternionBasis_mul_eq_zero (F : Fin 4 → Fin 4 → ℝ) (hs : ∀ i j, F j i = -F i j) (h1 : F 0 1 + F 2 3 = 0)
    (h2 : F 0 2 + F 3 1 = 0) (h3 : F 0 3 + F 1 2 = 0) (p : ℍ) :
    ∑ i, ∑ m, quaternionCoords (p * quaternionBasis i) m * F m i = 0 := by
  rw [eq_antiSelfDualSkewMatrix F hs h1 h2 h3]
  simp [antiSelfDualSkewMatrix, Fin.sum_univ_four, quaternionCoords, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]
  ring

theorem sum_sq_mul_antiSelfDualSkewMatrix (a b c : ℝ) (x : Fin 4 → ℝ) :
    ∑ j, (∑ m, x m * antiSelfDualSkewMatrix a b c m j) ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2) * ∑ m, x m ^ 2 := by
  simp [antiSelfDualSkewMatrix, Fin.sum_univ_four]
  ring

theorem toQuaternion_single (i : Fin 4) : toQuaternion (EuclideanSpace.single i 1) = quaternionBasis i := by
  fin_cases i <;> ext <;> simp [toQuaternion, quaternionBasis, PiLp.single_apply]

theorem finset_sum_apply_coord {κ ι : Type} (t : Finset ι) (f : ι → EuclideanSpace ℝ κ) (α : κ) :
    (∑ i ∈ t, f i) α = ∑ i ∈ t, f i α := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

theorem selfDualPart_apply (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) :
    selfDualComponents _ F 0 = F 0 1 + F 2 3 ∧ selfDualComponents _ F 1 = F 0 2 + F 3 1 ∧ selfDualComponents _ F 2 = F 0 3 + F 1 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [selfDualComponents, piLpCLM_apply]

theorem antiSelfDualPart_apply (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) :
    antiSelfDualComponents _ F 0 = F 0 1 - F 2 3 ∧ antiSelfDualComponents _ F 1 = F 0 2 - F 3 1 ∧ antiSelfDualComponents _ F 2 = F 0 3 - F 1 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [antiSelfDualComponents, piLpCLM_apply]

theorem sum_leftRightMulCLM_single_smul_eq_zero_of_selfDualPart_eq_zero (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (hs : ∀ i j, F j i = -F i j) (hP : selfDualComponents _ F = 0) (p : ℍ) :
    ∑ i, ∑ m, leftRightMulCLM p 1 (EuclideanSpace.single i 1) m • F m i = 0 := by
  obtain ⟨h1, h2, h3⟩ := selfDualPart_apply F
  rw [hP] at h1 h2 h3
  ext α
  simp only [finset_sum_apply_coord, PiLp.smul_apply, smul_eq_mul, leftRightMulCLM_apply_eq_quaternionCoords, toQuaternion_single, star_one,
    mul_one, PiLp.zero_apply]
  apply sum_quaternionCoords_mul_quaternionBasis_mul_eq_zero (fun i j => F i j α)
  · intro i j; simp [hs i j]
  · have := congrArg (fun v : InfinitesimalGaugeAlgebra r s => v α) h1; simpa using this.symm
  · have := congrArg (fun v : InfinitesimalGaugeAlgebra r s => v α) h2; simpa using this.symm
  · have := congrArg (fun v : InfinitesimalGaugeAlgebra r s => v α) h3; simpa using this.symm

theorem antiSelfDualPart_eq_zero_of_contract_eq_zero (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (hs : ∀ i j, F j i = -F i j) (hP : selfDualComponents _ F = 0) (x : RealFourSpace)
    (hx : x ≠ 0) (h : ∀ j, ∑ m, x m • F m j = 0) : antiSelfDualComponents _ F = 0 := by
  obtain ⟨h1, h2, h3⟩ := selfDualPart_apply F
  rw [hP] at h1 h2 h3
  obtain ⟨k1, k2, k3⟩ := antiSelfDualPart_apply F
  have hS : 0 < ∑ m, x m ^ 2 := by
    have e : ∑ m, x m ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp
    rw [e]; have := norm_pos_iff.mpr hx; positivity
  have comp : ∀ α : GaugeAlgebraBasisIndex r s, F 0 1 α = 0 ∧ F 0 2 α = 0 ∧ F 0 3 α = 0 ∧ F 2 3 α = -F 0 1 α ∧
      F 3 1 α = -F 0 2 α ∧ F 1 2 α = -F 0 3 α := by
    intro α
    have g1 := congrArg (fun v : InfinitesimalGaugeAlgebra r s => v α) h1
    have g2 := congrArg (fun v : InfinitesimalGaugeAlgebra r s => v α) h2
    have g3 := congrArg (fun v : InfinitesimalGaugeAlgebra r s => v α) h3
    simp only [PiLp.zero_apply, PiLp.add_apply] at g1 g2 g3
    have hM := eq_antiSelfDualSkewMatrix (fun i j => F i j α) (fun i j => by simp [hs i j]) g1.symm g2.symm g3.symm
    have hk := sum_sq_mul_antiSelfDualSkewMatrix (F 0 1 α) (F 0 2 α) (F 0 3 α) (fun m => x m)
    have hz : ∀ j, ∑ m, x m * antiSelfDualSkewMatrix (F 0 1 α) (F 0 2 α) (F 0 3 α) m j = 0 := by
      intro j
      have := congrArg (fun v : InfinitesimalGaugeAlgebra r s => v α) (h j)
      simp only [finset_sum_apply_coord, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [congrFun (congrFun hM m) j]
    simp only [hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero] at hk
    have ha : F 0 1 α ^ 2 + F 0 2 α ^ 2 + F 0 3 α ^ 2 = 0 := by
      rcases mul_eq_zero.mp hk.symm with h | h
      · exact h
      · linarith
    have a1 : F 0 1 α = 0 := by nlinarith [sq_nonneg (F 0 1 α), sq_nonneg (F 0 2 α), sq_nonneg (F 0 3 α)]
    have a2 : F 0 2 α = 0 := by nlinarith [sq_nonneg (F 0 1 α), sq_nonneg (F 0 2 α), sq_nonneg (F 0 3 α)]
    have a3 : F 0 3 α = 0 := by nlinarith [sq_nonneg (F 0 1 α), sq_nonneg (F 0 2 α), sq_nonneg (F 0 3 α)]
    refine ⟨a1, a2, a3, by linarith, by linarith, by linarith⟩
  ext a α
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := comp α
  fin_cases a
  · simp only [Fin.zero_eta, PiLp.zero_apply]; rw [k1]; simp [c1, c4]
  · simp only [Fin.mk_one, PiLp.zero_apply]; rw [k2]; simp [c2, c5]
  · show antiSelfDualComponents _ F 2 α = 0; rw [k3]; simp [c3, c6]

end InvariantAntiSelfDualPotential
end MonopoleEquations
