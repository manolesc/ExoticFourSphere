import MonopoleEquations.GaugeRepresentations.IrreducibleSummands
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentations
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace QuaternionicInvariantSubspace
variable {r s : ℕ}

def ofRealVec {β : Type} (u : β → ℝ) : β → ℍ := fun i => ((u i : ℝ) : ℍ)

def ofRealVecLinearMap {β : Type} : (β → ℝ) →ₗ[ℝ] (β → ℍ) where
  toFun := ofRealVec
  map_add' x y := by funext i; simp [ofRealVec]
  map_smul' c x := by funext i; simp [ofRealVec, Quaternion.coe_mul_eq_smul]

theorem ofRealVecLinearMap_apply {β : Type} (u : β → ℝ) : ofRealVecLinearMap u = ofRealVec u := rfl

theorem coe_sum {β : Type} (t : Finset β) (f : β → ℝ) :
    ((∑ i ∈ t, f i : ℝ) : ℍ) = ∑ i ∈ t, (f i : ℍ) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Quaternion.coe_add, ih]

theorem coe_re_eq_smul_sub_imaginaryUnits (c : ℍ) : ((c.re : ℝ) : ℍ) =
    (1 / 4 : ℝ) • (c - imaginaryUnits 0 * (c * imaginaryUnits 0) - imaginaryUnits 1 * (c * imaginaryUnits 1) - imaginaryUnits 2 * (c * imaginaryUnits 2)) := by
  ext <;> simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem re_star_mul_self (a : ℍ) : (star a * a).re = Quaternion.normSq a := by
  rw [Quaternion.star_mul_self]; simp

theorem eq_zero_or_eq_full_of_invariant_of_ofRealVec {β : Type} [Fintype β] [DecidableEq β] (N : Submodule ℝ (β → ℍ))
    (hL : ∀ w ∈ N, ∀ a : ℍ, (fun i => a * w i) ∈ N)
    (hR : ∀ w ∈ N, ∀ k : Fin 3, (fun i => w i * imaginaryUnits k) ∈ N)
    (hirr : ∀ u : β → ℝ, u ≠ 0 → ofRealVec u ∈ N → ∀ q, ofRealVec (Pi.single q 1) ∈ N) :
    N = ⊥ ∨ N = ⊤ := by
  by_cases h : N = ⊥
  · exact Or.inl h
  right
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨p, hp⟩ : ∃ p, w p ≠ 0 := by
    by_contra hc; exact hw0 (funext fun i => by_contra fun hi => hc ⟨i, hi⟩)
  have hre : ∀ z ∈ N, ofRealVec (fun i => (z i).re) ∈ N := by
    intro z hz
    have e : ofRealVec (fun i => (z i).re) = (1 / 4 : ℝ) • (z - (fun i => imaginaryUnits 0 * (z i * imaginaryUnits 0))
        - (fun i => imaginaryUnits 1 * (z i * imaginaryUnits 1)) - (fun i => imaginaryUnits 2 * (z i * imaginaryUnits 2))) := by
      funext i; simp only [ofRealVec, Pi.smul_apply, Pi.sub_apply]; exact coe_re_eq_smul_sub_imaginaryUnits (z i)
    rw [e]
    exact N.smul_mem _ (N.sub_mem (N.sub_mem (N.sub_mem hz (hL _ (hR _ hz 0) _))
      (hL _ (hR _ hz 1) _)) (hL _ (hR _ hz 2) _))
  have hu := hre _ (hL _ hw (star (w p)))
  have hu0 : (fun i => (star (w p) * w i).re) ≠ 0 := by
    intro h0
    have := congrFun h0 p
    simp only [Pi.zero_apply, re_star_mul_self] at this
    exact hp (Quaternion.normSq_eq_zero.mp this)
  have he := hirr _ hu0 hu
  rw [eq_top_iff]
  intro z _
  have ez : z = ∑ q, (fun i => z q * ofRealVec (Pi.single q 1) i) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp [ofRealVec]
    · intro b _ hb; simp [ofRealVec, Ne.symm hb]
    · simp
  rw [ez]
  exact N.sum_mem fun q _ => hL _ (he q) _

theorem eq_zero_or_eq_full_of_fin_one (N : Submodule ℝ (Fin 1 → ℍ)) (hL : ∀ w ∈ N, ∀ a : ℍ, (fun i => a * w i) ∈ N) :
    N = ⊥ ∨ N = ⊤ := by
  by_cases h : N = ⊥
  · exact Or.inl h
  right
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hp : w 0 ≠ 0 := by
    intro h0; apply hw0; funext i; fin_cases i; exact h0
  rw [eq_top_iff]
  intro z _
  have ez : z = fun i => (z 0 * (w 0)⁻¹) * w i := by
    funext i; fin_cases i; simp [mul_assoc, inv_mul_cancel₀ hp]
  rw [ez]; exact hL _ hw _

theorem isIrreducibleOn_of_block {ι β : Type} [Fintype ι] (P : QuaternionicRepresentation r s (QuaternionInnerProductSpace ι)) (π : QuaternionInnerProductSpace ι →L[ℝ] QuaternionInnerProductSpace ι)
    (emb : (β → ℍ) →ₗ[ℝ] QuaternionInnerProductSpace ι) (res : QuaternionInnerProductSpace ι → β → ℍ) (hπ : ∀ v, π v = emb (res v))
    (hq : ∀ a w, P.quaternionMul a (emb w) = emb (fun i => a * w i))
    (F : InfinitesimalGaugeAlgebra r s → (β → ℍ) → β → ℍ) (hρ : ∀ ξ w, P.infinitesimalAction ξ (emb w) = emb (F ξ w))
    (hcore : ∀ N : Submodule ℝ (β → ℍ),
      (∀ w ∈ N, (∀ a : ℍ, (fun i => a * w i) ∈ N) ∧ ∀ ξ, F ξ w ∈ N) → N = ⊥ ∨ N = ⊤) :
    P.IsIrreducibleOn π := by
  intro N hN
  have key : ∀ w ∈ N.comap emb, (∀ a : ℍ, (fun i => a * w i) ∈ N.comap emb) ∧
      ∀ ξ, F ξ w ∈ N.comap emb := by
    intro w hw
    have hw' : emb w ∈ N := Submodule.mem_comap.mp hw
    refine ⟨fun a => ?_, fun ξ => ?_⟩
    · rw [Submodule.mem_comap, ← hq]; exact (hN _ hw').2.1 a
    · rw [Submodule.mem_comap, ← hρ]; exact (hN _ hw').2.2 ξ
  rcases hcore (N.comap emb) key with h | h
  · left
    rw [eq_bot_iff]; intro v hv
    have h1 := (hN v hv).1
    have h2 : res v ∈ N.comap emb := by
      rw [Submodule.mem_comap, ← hπ, h1]; exact hv
    rw [h, Submodule.mem_bot] at h2
    rw [Submodule.mem_bot, ← h1, hπ, h2, map_zero]
  · right; intro v
    rw [hπ]
    have : res v ∈ N.comap emb := by rw [h]; trivial
    exact this

end QuaternionicInvariantSubspace
end MonopoleEquations
