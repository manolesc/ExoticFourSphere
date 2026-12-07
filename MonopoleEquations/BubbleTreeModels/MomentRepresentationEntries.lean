import MonopoleEquations.BubbleTreeModels.EquivariantMultisection
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace MomentOrthogonalRepresentation

variable {r L J : ℕ}

theorem apply_eq_sum_entry (g : StandardInnerSpaceEnd r) (v : StandardInnerSpace r) (a : Fin r) : g v a = ∑ c, g.entry a c * v c := by
  have hv : v = ∑ c, v c • EuclideanSpace.single c (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul, StandardInnerSpaceEnd.entry, mul_comm]

theorem entry_mul (g h : StandardInnerSpaceEnd r) (a b : Fin r) : (g * h).entry a b = ∑ c, g.entry a c * h.entry c b := by
  show g (h (EuclideanSpace.single b 1)) a = _
  rw [apply_eq_sum_entry]; rfl

theorem entry_one (a b : Fin r) : (1 : StandardInnerSpaceEnd r).entry a b = if a = b then 1 else 0 := by
  simp [StandardInnerSpaceEnd.entry]

theorem entry_star (g : StandardInnerSpaceEnd r) (a b : Fin r) : (star g).entry a b = g.entry b a := by
  have h1 := ContinuousLinearMap.adjoint_inner_left g (EuclideanSpace.single a (1:ℝ))
    (EuclideanSpace.single b (1:ℝ))
  rw [← ContinuousLinearMap.star_eq_adjoint] at h1
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] at h1
  simp only [StandardInnerSpaceEnd.entry]
  simpa [mul_comm] using h1

theorem act_apply (g : StandardInnerSpaceEnd r) (m : MomentSpaceUpToOrder r L J) (I : Σ j : Fin (J + 1), (Fin j → Fin r × Fin L)) :
    MomentSpaceUpToOrder.act g m I = ∑ b : Fin I.1 → Fin r, (∏ i, g.entry (I.2 i).1 (b i)) *
      m ⟨I.1, fun i => (b i, (I.2 i).2)⟩ := rfl

theorem act_one : (MomentSpaceUpToOrder.act (1 : StandardInnerSpaceEnd r) : MomentSpaceUpToOrder r L J →L[ℝ] MomentSpaceUpToOrder r L J) = 1 := by
  ext m I
  rw [act_apply]
  rw [Fintype.sum_eq_single (fun i => (I.2 i).1)]
  · simp [entry_one]
  · intro b hb
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ (I.2 i).1 := by
      by_contra h; exact hb (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [entry_one, Ne.symm hi]), zero_mul]

theorem act_mul (g h : StandardInnerSpaceEnd r) :
    (MomentSpaceUpToOrder.act (g * h) : MomentSpaceUpToOrder r L J →L[ℝ] MomentSpaceUpToOrder r L J) = MomentSpaceUpToOrder.act g * MomentSpaceUpToOrder.act h := by
  ext m I
  rw [ContinuousLinearMap.mul_apply, act_apply, act_apply]
  simp_rw [act_apply, entry_mul, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

theorem contDiff_act : ContDiff ℝ ∞ (fun g : StandardInnerSpaceEnd r => (MomentSpaceUpToOrder.act g : MomentSpaceUpToOrder r L J →L[ℝ] MomentSpaceUpToOrder r L J)) := by
  rw [contDiff_clm_apply_iff]
  intro m
  rw [contDiff_euclidean]
  intro I
  simp_rw [act_apply]
  refine ContDiff.sum fun b _ => ContDiff.mul (contDiff_prod fun i _ => ?_) contDiff_const
  have h1 : ContDiff ℝ ∞ fun g : StandardInnerSpaceEnd r => g (EuclideanSpace.single (b i) (1:ℝ)) :=
    contDiff_id.clm_apply contDiff_const
  exact (contDiff_euclidean.1 h1) (I.2 i).1

end MomentOrthogonalRepresentation
end MonopoleEquations
