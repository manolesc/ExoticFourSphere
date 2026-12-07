import MonopoleEquations.BubbleTreeModels.EquivariantMultisection
open scoped ContDiff Topology RealInnerProductSpace
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace EquivariantMultisectionSpan

variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def smoothBumpBelowSq (c t : ℝ) : ℝ := Real.smoothTransition (c ^ 2 - t)

lemma smoothBumpBelowSq_nonneg (c t : ℝ) : 0 ≤ smoothBumpBelowSq c t := Real.smoothTransition.nonneg _
lemma smoothBumpBelowSq_le_one (c t : ℝ) : smoothBumpBelowSq c t ≤ 1 := Real.smoothTransition.le_one _
lemma smoothBumpBelowSq_pos {c t : ℝ} (h : t < c ^ 2) : 0 < smoothBumpBelowSq c t :=
  Real.smoothTransition.pos_of_pos (by linarith)
lemma smoothBumpBelowSq_eq_zero {c t : ℝ} (h : c ^ 2 ≤ t) : smoothBumpBelowSq c t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
lemma contDiff_smoothBumpBelowSq (c : ℝ) : ContDiff ℝ ∞ (smoothBumpBelowSq c) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

lemma orthogonalRep_star_apply_apply (R : OrthogonalRep r E) {g : StandardInnerSpaceEnd r} (hg : g ∈ unitary (StandardInnerSpaceEnd r)) (e : E) :
    R.toFun (star g) (R.toFun g e) = e := by
  rw [← ContinuousLinearMap.mul_apply, ← R.map_mul, Unitary.star_mul_self_of_mem hg, R.map_one]; rfl

lemma orthogonalRep_apply_star_apply (R : OrthogonalRep r E) {g : StandardInnerSpaceEnd r} (hg : g ∈ unitary (StandardInnerSpaceEnd r)) (e : E) :
    R.toFun g (R.toFun (star g) e) = e := by
  rw [← ContinuousLinearMap.mul_apply, ← R.map_mul, Unitary.mul_star_self_of_mem hg, R.map_one]; rfl

variable {R : OrthogonalRep r E} {e₀ : E} {Γ : Finset (StandardInnerSpaceEnd r)}

section
variable (hΓ : ∀ g, g ∈ Γ ↔ g ∈ unitary (StandardInnerSpaceEnd r) ∧ R.toFun g e₀ = e₀)
include hΓ

lemma mem_unitary_of_mem {a : StandardInnerSpaceEnd r} (ha : a ∈ Γ) : a ∈ unitary (StandardInnerSpaceEnd r) := ((hΓ a).1 ha).1

lemma one_mem : (1 : StandardInnerSpaceEnd r) ∈ Γ := (hΓ 1).2 ⟨Submonoid.one_mem _, by rw [R.map_one]; rfl⟩

lemma mul_mem {a b : StandardInnerSpaceEnd r} (ha : a ∈ Γ) (hb : b ∈ Γ) : a * b ∈ Γ := by
  obtain ⟨ua, fa⟩ := (hΓ a).1 ha
  obtain ⟨ub, fb⟩ := (hΓ b).1 hb
  refine (hΓ _).2 ⟨Submonoid.mul_mem _ ua ub, ?_⟩
  rw [R.map_mul, ContinuousLinearMap.mul_apply, fb, fa]

lemma star_mem {a : StandardInnerSpaceEnd r} (ha : a ∈ Γ) : star a ∈ Γ := by
  obtain ⟨ua, fa⟩ := (hΓ a).1 ha
  refine (hΓ _).2 ⟨Unitary.star_mem ua, ?_⟩
  conv_lhs => rw [← fa]
  exact orthogonalRep_star_apply_apply R ua e₀

lemma map_mul_left_eq_self {h : StandardInnerSpaceEnd r} (hh : h ∈ Γ) : Γ.val.map (fun γ => h * γ) = Γ.val := by
  have uh := mem_unitary_of_mem hΓ hh
  have hinj : Function.Injective (fun γ : StandardInnerSpaceEnd r => h * γ) := by
    intro a b hab
    have := congrArg (fun y => star h * y) hab
    simpa [← mul_assoc, Unitary.star_mul_self_of_mem uh] using this
  refine ((Γ.nodup.map hinj).ext Γ.nodup).2 fun y => ?_
  simp only [Multiset.mem_map, Finset.mem_val]
  constructor
  · rintro ⟨γ, hγ, rfl⟩; exact mul_mem hΓ hh hγ
  · intro hy
    refine ⟨star h * y, mul_mem hΓ (star_mem hΓ hh) hy, ?_⟩
    rw [← mul_assoc, Unitary.mul_star_self_of_mem uh, one_mul]

end

lemma val_map_eq_univ_map_equivFin_symm {α : Type} (Γ : Finset (StandardInnerSpaceEnd r)) (f : StandardInnerSpaceEnd r → α) :
    Γ.val.map f = (Finset.univ : Finset (Fin Γ.card)).val.map (fun j => f (Γ.equivFin.symm j)) := by
  have key : (Finset.univ : Finset (Fin Γ.card)).val.map (fun j => (Γ.equivFin.symm j : StandardInnerSpaceEnd r))
      = Γ.val := by
    have hinj : Function.Injective (fun j : Fin Γ.card => (Γ.equivFin.symm j : StandardInnerSpaceEnd r)) :=
      Subtype.val_injective.comp Γ.equivFin.symm.injective
    refine ((Finset.univ.nodup.map hinj).ext Γ.nodup).2 fun y => ?_
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩; exact (Γ.equivFin.symm j).2
    · intro hy; exact ⟨Γ.equivFin ⟨y, hy⟩, by simp⟩
  rw [← key, Multiset.map_map]; rfl

lemma exists_norm_le_one_linearIndependent_apply (hU : ∀ γ ∈ Γ, γ ∈ unitary (StandardInnerSpaceEnd r)) :
    ∀ k ≤ r, ∃ w : Fin k → StandardInnerSpace r, (∀ i, ‖w i‖ ≤ 1) ∧ ∀ γ : Fin k → StandardInnerSpaceEnd r, (∀ i, γ i ∈ Γ) →
      LinearIndependent ℝ (fun i => γ i (w i)) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨Fin.elim0, fun i => i.elim0, fun γ _ => linearIndependent_empty_type⟩
  | succ k ih =>
    intro hk
    obtain ⟨w, hw1, hwi⟩ := ih (by omega)
    let p : (Fin k → Γ) × Γ → Submodule ℝ (StandardInnerSpace r) := fun q =>
      (Submodule.span ℝ (range fun i => ((q.1 i : StandardInnerSpaceEnd r) (w i)))).comap ((q.2 : StandardInnerSpaceEnd r) : StandardInnerSpace r →ₗ[ℝ] StandardInnerSpace r)
    have hp : ∀ q, p q ≠ ⊤ := by
      intro q hq
      have hsurj : Submodule.span ℝ (range fun i => ((q.1 i : StandardInnerSpaceEnd r) (w i))) = ⊤ := by
        rw [eq_top_iff]
        intro y _
        have : star (q.2 : StandardInnerSpaceEnd r) y ∈ p q := hq ▸ Submodule.mem_top
        simpa [p, ← ContinuousLinearMap.mul_apply, Unitary.mul_star_self_of_mem (hU _ q.2.2)] using this
      have h1 := finrank_range_le_card (R := ℝ) (fun i => ((q.1 i : StandardInnerSpaceEnd r) (w i)))
      rw [Set.finrank, hsurj, finrank_top, finrank_euclideanSpace_fin, Fintype.card_fin] at h1
      omega
    obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
    set t : ℝ := (1 + ‖x‖)⁻¹ with ht
    have htpos : 0 < t := by positivity
    refine ⟨Fin.cons (t • x) w, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero, norm_smul, Real.norm_eq_abs, ht]
        rw [abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]; linarith
      · simpa using hw1 j
    · intro γ hγ
      have hfun : (fun i => γ i ((Fin.cons (t • x) w : Fin (k+1) → StandardInnerSpace r) i)) =
          Fin.cons (γ 0 (t • x)) (fun i => γ i.succ (w i)) := by
        funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      rw [hfun, linearIndependent_fin_cons]
      refine ⟨hwi _ (fun i => hγ _), fun hmem => ?_⟩
      apply hx (fun i => ⟨γ i.succ, hγ _⟩, ⟨γ 0, hγ 0⟩)
      simp only [p, Submodule.mem_comap, ContinuousLinearMap.coe_coe]
      rw [map_smul] at hmem
      exact (Submodule.smul_mem_iff _ htpos.ne').1 hmem

end EquivariantMultisectionSpan
end MonopoleEquations
