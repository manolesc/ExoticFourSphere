import MonopoleEquations.BubbleTreeModels.MomentRepresentationEntries
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace MomentOrthogonalRepresentation

variable {r L J : ℕ}

theorem sum_pi_prod_eq_sum_sum {j : ℕ} (F : (Fin j → Fin r × Fin L) → ℝ) :
    ∑ K, F K = ∑ a : Fin j → Fin r, ∑ l : Fin j → Fin L, F (fun i => (a i, l i)) := by
  rw [← (Equiv.arrowProdEquivProdArrow (Fin j) (fun _ => Fin r) (fun _ => Fin L)).symm.sum_comp,
    Fintype.sum_prod_type]
  rfl

theorem sum_sum_sum_swap_outer {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → ℝ) :
    ∑ a, ∑ l, ∑ b, F a l b = ∑ b, ∑ l, ∑ a, F a l b :=
  calc ∑ a, ∑ l, ∑ b, F a l b = ∑ a, ∑ b, ∑ l, F a l b := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ l, F a l b := Finset.sum_comm
    _ = ∑ b, ∑ l, ∑ a, F a l b := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem inner_act_eq_inner_act_star (g : StandardInnerSpaceEnd r) (m m' : MomentSpaceUpToOrder r L J) :
    ⟪MomentSpaceUpToOrder.act g m, m'⟫ = ⟪m, MomentSpaceUpToOrder.act (star g) m'⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, act_apply, entry_star]
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_pi_prod_eq_sum_sum, sum_pi_prod_eq_sum_sum]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine (sum_sum_sum_swap_outer _).trans <| Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun a _ => ?_
  ring

theorem norm_act_of_mem_unitary (g : StandardInnerSpaceEnd r) (hg : g ∈ unitary (StandardInnerSpaceEnd r)) (m : MomentSpaceUpToOrder r L J) :
    ‖MomentSpaceUpToOrder.act g m‖ = ‖m‖ := by
  have h : ‖MomentSpaceUpToOrder.act g m‖ ^ 2 = ‖m‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_act_eq_inner_act_star,
      ← ContinuousLinearMap.mul_apply, ← act_mul, Unitary.star_mul_self_of_mem hg, act_one]
    rfl
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem moments_act (g : StandardInnerSpaceEnd r) (X : FrameSamples r L) :
    FrameSamples.moments J (FrameSamples.act g X) = MomentSpaceUpToOrder.act g (FrameSamples.moments (L := L) J X) := by
  ext I
  rw [act_apply]
  show ∏ i, ∑ b, g.entry (I.2 i).1 b * X (b, (I.2 i).2) = _
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.prod_mul_distrib]
  rfl

def momentOrthogonalRep (r L J : ℕ) : OrthogonalRep r (MomentSpaceUpToOrder r L J) where
  toFun := MomentSpaceUpToOrder.act
  contDiff := contDiff_act
  map_one := act_one
  map_mul := act_mul
  norm_map_of_mem_unitary := norm_act_of_mem_unitary

end MomentOrthogonalRepresentation

theorem existsMomentRepresentation : ExistsMomentRepresentation := fun r L J =>
  ⟨MomentOrthogonalRepresentation.momentOrthogonalRep r L J, fun _ => rfl, fun g X => MomentOrthogonalRepresentation.moments_act g X⟩

instance instFactExistsMomentRepresentation : Fact ExistsMomentRepresentation := ⟨existsMomentRepresentation⟩

end MonopoleEquations
