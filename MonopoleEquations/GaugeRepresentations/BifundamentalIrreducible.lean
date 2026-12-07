import MonopoleEquations.GaugeRepresentations.IrreducibleBlockCriterion
import MonopoleEquations.GaugeRepresentations.PhaseBlockProjections
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace QuaternionicInvariantSubspace
open UnitChargeBlockCriterion

def bifundamentalRotationGenerator (m : Fin 3) (u : BifundamentalIndex → ℝ) : BifundamentalIndex → ℝ :=
  fun i => ∑ l, imCoords (imaginaryUnits m * imaginaryUnits l - imaginaryUnits l * imaginaryUnits m) i.2 * u (i.1, l)

def bifundamentalPhaseGenerator (u : BifundamentalIndex → ℝ) : BifundamentalIndex → ℝ := fun i => ∑ b, complexMulMatrix Complex.I i.1 b * u (b, i.2)

theorem imCoords_commutator_imaginaryUnits (m l k : Fin 3) : imCoords (imaginaryUnits m * imaginaryUnits l - imaginaryUnits l * imaginaryUnits m) k = 2 * alternatingSymbolThree m l k := by
  fin_cases m <;> fin_cases l <;> fin_cases k <;>
    simp [imCoords, imaginaryUnits, alternatingSymbolThree, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> norm_num

theorem bifundamentalRotationGenerator_apply (m : Fin 3) (u : BifundamentalIndex → ℝ) (a : Fin 2) (k : Fin 3) :
    bifundamentalRotationGenerator m u (a, k) = ∑ l, 2 * alternatingSymbolThree m l k * u (a, l) := by simp [bifundamentalRotationGenerator, imCoords_commutator_imaginaryUnits]

theorem ofRealVec_bifundamentalRotationGenerator (m : Fin 3) (u : BifundamentalIndex → ℝ) : ofRealVec (bifundamentalRotationGenerator m u) = fun i => bifundamentalAction 0 (imaginaryUnits m) 0 (ofRealVec u) i := by
  funext i; simp [bifundamentalAction, ofRealVec, bifundamentalRotationGenerator, coe_sum, Quaternion.coe_mul_eq_smul]

theorem ofRealVec_bifundamentalPhaseGenerator (u : BifundamentalIndex → ℝ) : ofRealVec (bifundamentalPhaseGenerator u) = fun i => bifundamentalAction 0 0 1 (ofRealVec u) i := by
  funext i; simp [bifundamentalAction, ofRealVec, bifundamentalPhaseGenerator, coe_sum, Quaternion.coe_mul_eq_smul, imCoords_zero]

theorem add_smul_bifundamentalRotationGenerator_comp_self (k : Fin 3) (u : BifundamentalIndex → ℝ) :
    u + (1 / 4 : ℝ) • bifundamentalRotationGenerator k (bifundamentalRotationGenerator k u) = fun i => if i.2 = k then u i else 0 := by
  funext ⟨a, l⟩
  fin_cases k <;> fin_cases l <;> simp [bifundamentalRotationGenerator_apply, Fin.sum_univ_three, alternatingSymbolThree] <;> ring

theorem bifundamentalPhaseGenerator_single (k : Fin 3) : bifundamentalPhaseGenerator (Pi.single (0, k) 1) = Pi.single (1, k) 1 := by
  funext ⟨b, l⟩
  fin_cases b <;> simp [bifundamentalPhaseGenerator, complexMulMatrix, Fin.sum_univ_two, Pi.single_apply]

theorem bifundamentalRotationGenerator_single_apply (m k : Fin 3) (b b' : Fin 2) (l' : Fin 3) :
    bifundamentalRotationGenerator m (Pi.single (b, k) 1) (b', l') = if b' = b then 2 * alternatingSymbolThree m k l' else 0 := by
  rw [bifundamentalRotationGenerator_apply]
  by_cases hb : b' = b
  · subst hb; simp [Pi.single_apply]
  · simp [Pi.single_apply, hb]

theorem sum_alternatingSymbol_mul_alternatingSymbol (k l l' : Fin 3) (h : k ≠ l) :
    (∑ m, alternatingSymbolThree m k l * alternatingSymbolThree m k l') = if l' = l then 1 else 0 := by
  fin_cases k <;> fin_cases l <;> fin_cases l' <;> simp_all [alternatingSymbolThree, Fin.sum_univ_three]

theorem single_eq_smul_sum_bifundamentalRotationGenerator_single (b : Fin 2) (k l : Fin 3) (h : k ≠ l) :
    (Pi.single (b, l) 1 : BifundamentalIndex → ℝ) = (1 / 2 : ℝ) • ∑ m, alternatingSymbolThree m k l • bifundamentalRotationGenerator m (Pi.single (b, k) 1) := by
  funext ⟨b', l'⟩
  simp only [Pi.smul_apply, Finset.sum_apply, bifundamentalRotationGenerator_single_apply, smul_eq_mul]
  by_cases hb : b' = b
  · subst hb
    simp only [if_true, Pi.single_apply, Prod.mk.injEq, true_and]
    rw [show (∑ m, alternatingSymbolThree m k l * (2 * alternatingSymbolThree m k l')) = 2 * ∑ m, alternatingSymbolThree m k l * alternatingSymbolThree m k l' by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring, sum_alternatingSymbol_mul_alternatingSymbol k l l' h]
    split_ifs <;> norm_num
  · simp [Pi.single_apply, hb]

theorem forall_single_mem_bifundamental_of_ne_zero (N0 : Submodule ℝ (BifundamentalIndex → ℝ)) (hD : ∀ u ∈ N0, ∀ m, bifundamentalRotationGenerator m u ∈ N0)
    (hJ : ∀ u ∈ N0, bifundamentalPhaseGenerator u ∈ N0) (u : BifundamentalIndex → ℝ) (hu : u ∈ N0) (hu0 : u ≠ 0) :
    ∀ q, Pi.single q 1 ∈ N0 := by
  obtain ⟨⟨a, k⟩, hp⟩ : ∃ p, u p ≠ 0 := by
    by_contra hc; exact hu0 (funext fun i => by_contra fun hi => hc ⟨i, hi⟩)
  have hw : u + (1 / 4 : ℝ) • bifundamentalRotationGenerator k (bifundamentalRotationGenerator k u) ∈ N0 := N0.add_mem hu (N0.smul_mem _ (hD _ (hD _ hu k) k))
  rw [add_smul_bifundamentalRotationGenerator_comp_self] at hw
  set w : BifundamentalIndex → ℝ := fun i => if i.2 = k then u i else 0 with hwdef
  have h1 : 0 < u (a, k) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hp))
  have hs : 0 < u (0, k) ^ 2 + u (1, k) ^ 2 := by
    fin_cases a <;> simp at h1 <;> nlinarith [sq_nonneg (u (0, k)), sq_nonneg (u (1, k))]
  have e0 : (Pi.single (0, k) 1 : BifundamentalIndex → ℝ) =
      (u (0, k) / (u (0, k) ^ 2 + u (1, k) ^ 2)) • w - (u (1, k) / (u (0, k) ^ 2 + u (1, k) ^ 2)) • bifundamentalPhaseGenerator w := by
    funext ⟨b, l⟩
    rcases eq_or_ne l k with rfl | hl
    · fin_cases b <;> simp [hwdef, bifundamentalPhaseGenerator, complexMulMatrix, Fin.sum_univ_two, Pi.single_apply] <;> field_simp <;> ring
    · fin_cases b <;> simp [hwdef, bifundamentalPhaseGenerator, complexMulMatrix, Fin.sum_univ_two, Pi.single_apply, hl]
  have hk0 : (Pi.single (0, k) 1 : BifundamentalIndex → ℝ) ∈ N0 := by
    rw [e0]; exact N0.sub_mem (N0.smul_mem _ hw) (N0.smul_mem _ (hJ _ hw))
  have hk : ∀ b : Fin 2, (Pi.single (b, k) 1 : BifundamentalIndex → ℝ) ∈ N0 := by
    intro b; fin_cases b
    · exact hk0
    · have := hJ _ hk0; rwa [bifundamentalPhaseGenerator_single] at this
  rintro ⟨b, l⟩
  rcases eq_or_ne k l with rfl | hl
  · exact hk b
  · rw [single_eq_smul_sum_bifundamentalRotationGenerator_single b k l hl]
    exact N0.smul_mem _ (N0.sum_mem fun m _ => N0.smul_mem _ (hD _ (hk b) m))

theorem bifundamental_submodule_trivial_or_eq_top (N : Submodule ℝ (BifundamentalIndex → ℍ)) (hL : ∀ w ∈ N, ∀ a : ℍ, (fun i => a * w i) ∈ N)
    (h1 : ∀ w ∈ N, ∀ k, (fun i => bifundamentalAction (imaginaryUnits k) 0 0 w i) ∈ N)
    (h2 : ∀ w ∈ N, ∀ m, (fun i => bifundamentalAction 0 (imaginaryUnits m) 0 w i) ∈ N)
    (h3 : ∀ w ∈ N, (fun i => bifundamentalAction 0 0 1 w i) ∈ N) : N = ⊥ ∨ N = ⊤ := by
  refine eq_zero_or_eq_full_of_invariant_of_ofRealVec N hL (fun w hw k => ?_) (fun u hu0 hu q => ?_)
  · have e : (fun i => w i * imaginaryUnits k) = -(fun i => bifundamentalAction (imaginaryUnits k) 0 0 w i) := by
      funext i; simp [bifundamentalAction, imCoords_zero]
    rw [e]; exact N.neg_mem (h1 w hw k)
  · refine Submodule.mem_comap.mp (forall_single_mem_bifundamental_of_ne_zero (N.comap ofRealVecLinearMap) (fun u hu m => ?_) (fun u hu => ?_) u
      (Submodule.mem_comap.mpr hu) hu0 q)
    · rw [Submodule.mem_comap, ofRealVecLinearMap_apply, ofRealVec_bifundamentalRotationGenerator]; exact h2 _ (Submodule.mem_comap.mp hu) m
    · rw [Submodule.mem_comap, ofRealVecLinearMap_apply, ofRealVec_bifundamentalPhaseGenerator]; exact h3 _ (Submodule.mem_comap.mp hu)

end QuaternionicInvariantSubspace
end MonopoleEquations
