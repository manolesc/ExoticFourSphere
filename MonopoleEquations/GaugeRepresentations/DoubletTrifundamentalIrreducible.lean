import MonopoleEquations.GaugeRepresentations.IrreducibleBlockCriterion
import MonopoleEquations.GaugeRepresentations.PhaseBlockProjections
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace QuaternionicInvariantSubspace
open UnitChargeBlockCriterion QuaternionStarNorm

def complexPhaseGenerator (u : Fin 2 → ℝ) : Fin 2 → ℝ := fun a => ∑ b, complexMulMatrix Complex.I a b * u b

theorem ofRealVec_complexPhaseGenerator (u : Fin 2 → ℝ) : ofRealVec (complexPhaseGenerator u) = fun a => doubletAction 0 1 (ofRealVec u) a := by
  funext a; simp [doubletAction, ofRealVec, complexPhaseGenerator, coe_sum, Quaternion.coe_mul_eq_smul]

theorem forall_single_mem_doublet_of_ne_zero (N0 : Submodule ℝ (Fin 2 → ℝ)) (hJ : ∀ u ∈ N0, complexPhaseGenerator u ∈ N0) (u : Fin 2 → ℝ)
    (hu : u ∈ N0) (hu0 : u ≠ 0) : ∀ q, Pi.single q 1 ∈ N0 := by
  obtain ⟨a, hp⟩ : ∃ p, u p ≠ 0 := by
    by_contra hc; exact hu0 (funext fun i => by_contra fun hi => hc ⟨i, hi⟩)
  have h1 : 0 < u a ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hp))
  have hs : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    fin_cases a <;> simp at h1 <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have e0 : (Pi.single 0 1 : Fin 2 → ℝ) =
      (u 0 / (u 0 ^ 2 + u 1 ^ 2)) • u - (u 1 / (u 0 ^ 2 + u 1 ^ 2)) • complexPhaseGenerator u := by
    funext b
    fin_cases b <;> simp [complexPhaseGenerator, complexMulMatrix, Fin.sum_univ_two, Pi.single_apply] <;> field_simp <;> ring
  have h0 : (Pi.single 0 1 : Fin 2 → ℝ) ∈ N0 := by
    rw [e0]; exact N0.sub_mem (N0.smul_mem _ hu) (N0.smul_mem _ (hJ _ hu))
  have e1 : complexPhaseGenerator (Pi.single 0 1) = Pi.single 1 1 := by
    funext b; fin_cases b <;> simp [complexPhaseGenerator, complexMulMatrix, Fin.sum_univ_two, Pi.single_apply]
  intro q; fin_cases q
  · exact h0
  · have := hJ _ h0; rwa [e1] at this

theorem doublet_submodule_trivial_or_eq_top (N : Submodule ℝ (Fin 2 → ℍ)) (hL : ∀ w ∈ N, ∀ a : ℍ, (fun i => a * w i) ∈ N)
    (h1 : ∀ w ∈ N, ∀ k, (fun i => doubletAction (imaginaryUnits k) 0 w i) ∈ N)
    (h2 : ∀ w ∈ N, (fun i => doubletAction 0 1 w i) ∈ N) : N = ⊥ ∨ N = ⊤ := by
  refine eq_zero_or_eq_full_of_invariant_of_ofRealVec N hL (fun w hw k => ?_) (fun u hu0 hu q => ?_)
  · have e : (fun i => w i * imaginaryUnits k) = -(fun i => doubletAction (imaginaryUnits k) 0 w i) := by
      funext i; simp [doubletAction]
    rw [e]; exact N.neg_mem (h1 w hw k)
  · refine Submodule.mem_comap.mp (forall_single_mem_doublet_of_ne_zero (N.comap ofRealVecLinearMap) (fun u hu => ?_) u
      (Submodule.mem_comap.mpr hu) hu0 q)
    rw [Submodule.mem_comap, ofRealVecLinearMap_apply, ofRealVec_complexPhaseGenerator]; exact h2 _ (Submodule.mem_comap.mp hu)

def quaternionLeftMulImaginaryUnit (k : Fin 3) (u : Fin 4 → ℝ) : Fin 4 → ℝ := fun m => ∑ n, quaternionCoords (imaginaryUnits k * quaternionBasis n) m * u n

theorem ofRealVec_quaternionLeftMulImaginaryUnit (k : Fin 3) (u : Fin 4 → ℝ) : ofRealVec (quaternionLeftMulImaginaryUnit k u) = fun m => trifundamentalAction 0 (imaginaryUnits k) 0 (ofRealVec u) m := by
  funext m; simp [trifundamentalAction, ofRealVec, quaternionLeftMulImaginaryUnit, coe_sum, Quaternion.coe_mul_eq_smul]

theorem quaternionCoords_sum_smul (c : Fin 4 → ℝ) (f : Fin 4 → ℍ) :
    quaternionCoords (∑ n, c n • f n) = ∑ n, c n • quaternionCoords (f n) := by
  funext m
  change (MatrixRepresentationCriterion.quaternionCoordLinear m) (∑ n, c n • f n) = _
  rw [map_sum, Finset.sum_apply]
  simp only [map_smul]
  rfl

theorem quaternionBasis_zero : quaternionBasis 0 = 1 := by ext <;> simp [quaternionBasis]
theorem quaternionBasis_succ (j : Fin 3) : quaternionBasis j.succ = imaginaryUnits j := by fin_cases j <;> rfl

theorem quaternionCoords_quaternionBasis (q : Fin 4) : quaternionCoords (quaternionBasis q) = Pi.single q 1 := by
  funext m; fin_cases q <;> fin_cases m <;> simp [quaternionCoords, quaternionBasis, Pi.single_apply]

theorem forall_single_mem_trifundamental_of_ne_zero (N0 : Submodule ℝ (Fin 4 → ℝ)) (hT : ∀ u ∈ N0, ∀ k, quaternionLeftMulImaginaryUnit k u ∈ N0) (u : Fin 4 → ℝ)
    (hu : u ∈ N0) (hu0 : u ≠ 0) : ∀ q, Pi.single q 1 ∈ N0 := by
  set p : ℍ := ∑ n, u n • quaternionBasis n with hpdef
  have hcp : quaternionCoords p = u := quaternionCoords_sum_smul_quaternionBasis u
  have hp : p ≠ 0 := by
    intro h; apply hu0; rw [← hcp, h]; exact quaternionCoords_zero
  have hT' : ∀ k, quaternionCoords (imaginaryUnits k * p) = quaternionLeftMulImaginaryUnit k u := by
    intro k
    rw [hpdef, Finset.mul_sum]
    simp only [mul_smul_comm]
    rw [quaternionCoords_sum_smul]
    funext m; simp [quaternionLeftMulImaginaryUnit, Finset.sum_apply, mul_comm]
  have hj : ∀ j, quaternionCoords (quaternionBasis j * p) ∈ N0 := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [quaternionBasis_zero, one_mul, hcp]; exact hu
    · rw [quaternionBasis_succ, hT']; exact hT _ hu j
  intro q
  have e : quaternionBasis q = (quaternionBasis q * p⁻¹) * p := by rw [mul_assoc, inv_mul_cancel₀ hp, mul_one]
  rw [← quaternionCoords_quaternionBasis, e, eq_sum_quaternionCoords_smul_quaternionBasis (quaternionBasis q * p⁻¹), Finset.sum_mul]
  simp only [smul_mul_assoc]
  rw [quaternionCoords_sum_smul]
  exact N0.sum_mem fun j _ => N0.smul_mem _ (hj j)

theorem trifundamental_submodule_trivial_or_eq_top (N : Submodule ℝ (Fin 4 → ℍ)) (hL : ∀ w ∈ N, ∀ a : ℍ, (fun i => a * w i) ∈ N)
    (h1 : ∀ w ∈ N, ∀ k, (fun i => trifundamentalAction (imaginaryUnits k) 0 0 w i) ∈ N)
    (h2 : ∀ w ∈ N, ∀ k, (fun i => trifundamentalAction 0 (imaginaryUnits k) 0 w i) ∈ N) : N = ⊥ ∨ N = ⊤ := by
  refine eq_zero_or_eq_full_of_invariant_of_ofRealVec N hL (fun w hw k => ?_) (fun u hu0 hu q => ?_)
  · have e : (fun i => w i * imaginaryUnits k) = -(fun i => trifundamentalAction (imaginaryUnits k) 0 0 w i) := by
      funext i; simp [trifundamentalAction, quaternionCoords_zero]
    rw [e]; exact N.neg_mem (h1 w hw k)
  · refine Submodule.mem_comap.mp (forall_single_mem_trifundamental_of_ne_zero (N.comap ofRealVecLinearMap) (fun u hu k => ?_) u
      (Submodule.mem_comap.mpr hu) hu0 q)
    rw [Submodule.mem_comap, ofRealVecLinearMap_apply, ofRealVec_quaternionLeftMulImaginaryUnit]; exact h2 _ (Submodule.mem_comap.mp hu) k

end QuaternionicInvariantSubspace
end MonopoleEquations
