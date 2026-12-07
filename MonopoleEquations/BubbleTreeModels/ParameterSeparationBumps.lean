import MonopoleEquations.BubbleTreeModels.BubbleTreeIsomorphism
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PositiveScaleParameterMeasure

theorem exists_finset_dist_lt_of_coordinates_near {Θ A C E : Type} [TopologicalSpace Θ] [T2Space Θ] [Fintype A] [MetricSpace E]
    (Z : A → Set Θ) (hZ : ∀ a, IsCompact (Z a)) (co : A → Θ → C → ℝ) (ref : C → ℝ) (smp : A → Θ → E)
    (hco : ∀ a c, ContinuousOn (fun θ => co a θ c) (Z a)) (hsmp : ∀ a, ContinuousOn (smp a) (Z a))
    (F : Set E) (hF : ∀ a, ∀ θ ∈ Z a, (∀ c, co a θ c = ref c) → smp a θ ∈ F) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (S : Finset C) (ρ : ℝ), 0 < ρ ∧ ∀ a, ∀ θ ∈ Z a, (∀ c ∈ S, |co a θ c - ref c| < ρ) →
      ∃ x ∈ F, dist (smp a θ) x < δ := by
  classical
  let t : A → Finset C × ℕ → Set Θ := fun a i =>
    (⋂ c ∈ i.1, (Z a ∩ (fun θ => co a θ c) ⁻¹' Icc (ref c - 1 / ((i.2 : ℝ) + 1)) (ref c + 1 / ((i.2 : ℝ) + 1)))) ∩
      (Z a ∩ smp a ⁻¹' {y | ∀ x ∈ F, δ ≤ dist y x})
  have key : ∀ a, ∃ i, Z a ∩ t a i = ∅ := by
    intro a
    apply (hZ a).elim_directed_family_closed (t a)
    · intro i
      refine IsClosed.inter (isClosed_biInter fun c _ => ?_) ?_
      · exact (hco a c).preimage_isClosed_of_isClosed (hZ a).isClosed isClosed_Icc
      · refine (hsmp a).preimage_isClosed_of_isClosed (hZ a).isClosed ?_
        have : {y : E | ∀ x ∈ F, δ ≤ dist y x} = ⋂ x ∈ F, {y | δ ≤ dist y x} := by ext y; simp
        rw [this]
        exact isClosed_biInter fun x _ => isClosed_le continuous_const (continuous_id.dist continuous_const)
    · rw [Set.eq_empty_iff_forall_notMem]
      rintro θ ⟨hθZ, hθ⟩
      rw [Set.mem_iInter] at hθ
      have hc : ∀ c, co a θ c = ref c := by
        intro c
        have hn : ∀ n : ℕ, |co a θ c - ref c| ≤ 1 / ((n : ℝ) + 1) := by
          intro n
          have h1 := (hθ ({c}, n)).1
          simp only [Set.mem_iInter, Finset.mem_singleton] at h1
          have h2 := (h1 c rfl).2
          simp only [Set.mem_preimage, Set.mem_Icc] at h2
          rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
        by_contra hne
        have hpos : 0 < |co a θ c - ref c| := abs_pos.mpr (sub_ne_zero.mpr hne)
        obtain ⟨n, hn'⟩ := exists_nat_one_div_lt hpos
        linarith [hn n]
      have hm := hF a θ hθZ hc
      have h3 := ((hθ (∅, 0)).2).2 (smp a θ) hm
      simp at h3
      linarith
    · have mono : ∀ (i j : Finset C × ℕ), i.1 ⊆ j.1 → i.2 ≤ j.2 → t a j ⊆ t a i := by
        rintro i j hS hn θ ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        simp only [Set.mem_iInter] at h1 ⊢
        intro c hc
        have := h1 c (hS hc)
        refine ⟨this.1, ?_⟩
        have h4 := this.2
        simp only [Set.mem_preimage, Set.mem_Icc] at h4 ⊢
        have hle : 1 / ((j.2 : ℝ) + 1) ≤ 1 / ((i.2 : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast Nat.add_le_add_right hn 1
        constructor <;> linarith [h4.1, h4.2, hle]
      intro i j
      exact ⟨(i.1 ∪ j.1, max i.2 j.2), mono _ _ Finset.subset_union_left (le_max_left _ _),
        mono _ _ Finset.subset_union_right (le_max_right _ _)⟩
  choose i hi using key
  refine ⟨Finset.univ.biUnion fun a => (i a).1, 1 / (((Finset.univ.sup fun a => (i a).2 : ℕ) : ℝ) + 1),
    by positivity, ?_⟩
  intro a θ hθ hS
  by_contra hno
  push Not at hno
  have hmem : θ ∈ Z a ∩ t a (i a) := by
    refine ⟨hθ, ?_, hθ, fun x hx => hno x hx⟩
    simp only [Set.mem_iInter]
    intro c hc
    refine ⟨hθ, ?_⟩
    have hlt := hS c (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hc⟩)
    have hle : 1 / (((Finset.univ.sup fun a => (i a).2 : ℕ) : ℝ) + 1) ≤ 1 / (((i a).2 : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (i a).2 ≤ Finset.univ.sup fun a => (i a).2 := Finset.le_sup (f := fun a => (i a).2) (Finset.mem_univ a)
      exact_mod_cast Nat.add_le_add_right this 1
    rw [abs_lt] at hlt
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> linarith [hlt.1, hlt.2]
  rw [hi a] at hmem
  exact hmem

end PositiveScaleParameterMeasure
end MonopoleEquations

namespace MonopoleEquations
namespace PositiveScaleParameterMeasure

theorem exists_smooth_bump_eq_one (m : ℕ) (x₀ : StandardInnerSpace m) (ρ : ℝ) (hρ : 0 < ρ) : ∃ Ψ : StandardInnerSpace m → ℝ, IsSmoothTestFunction Ψ ∧ (∀ x, 0 ≤ Ψ x) ∧
    Ψ x₀ = 1 ∧ ∀ x, Ψ x ≠ 0 → dist x x₀ < ρ := by
  let f : ContDiffBump x₀ := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  refine ⟨f, ⟨f.contDiff, f.hasCompactSupport⟩, fun x => f.nonneg, f.one_of_mem_closedBall (by simp; positivity), ?_⟩
  intro x hx
  have : x ∈ Function.support (f : StandardInnerSpace m → ℝ) := hx
  rw [f.support_eq] at this
  exact this

theorem rows_independent_act_of_mem_unitary {k L : ℕ} (g : StandardInnerSpaceEnd k) (hg : g ∈ unitary (StandardInnerSpaceEnd k)) (X : FrameSamples k L)
    (hX : ∀ c : Fin k → ℝ, (∀ l, ∑ a, c a * X (a, l) = 0) → c = 0) :
    ∀ c : Fin k → ℝ, (∀ l, ∑ a, c a * FrameSamples.act g X (a, l) = 0) → c = 0 := by
  intro c hc
  let c' : Fin k → ℝ := fun b => ∑ a, c a * g.entry a b
  have h1 : c' = 0 := by
    apply hX
    intro l
    rw [← hc l]
    simp only [c', FrameSamples.act, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  let cv : StandardInnerSpace k := WithLp.toLp 2 c
  have h2 : star g cv = 0 := by
    ext b
    have e1 : (star g cv) b = ⟪EuclideanSpace.single b (1:ℝ), star g cv⟫ := by
      simp [EuclideanSpace.inner_single_left]
    rw [e1, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have : c' b = 0 := congrFun h1 b
    simp only [PiLp.zero_apply, WithLp.ofLp_zero, Pi.zero_apply]
    rw [← this]
    simp only [c', StandardInnerSpaceEnd.entry, cv, PiLp.inner_apply]
    simp [mul_comm]
  have h3 : cv = 0 := by
    have : g (star g cv) = cv := by
      have := Unitary.mul_star_self_of_mem hg
      calc g (star g cv) = (g * star g) cv := rfl
        _ = cv := by rw [this]; rfl
    rw [← this, h2, map_zero]
  funext a
  have := congrArg (fun v : StandardInnerSpace k => v a) h3
  simpa [cv] using this

end PositiveScaleParameterMeasure
end MonopoleEquations
