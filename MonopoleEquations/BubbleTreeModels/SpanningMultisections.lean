import MonopoleEquations.BubbleTreeModels.MultisectionSmoothBranches
open scoped ContDiff Topology RealInnerProductSpace
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace EquivariantMultisectionSpan

variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def equivariantMultisectionOfVector (R : OrthogonalRep r E) (e₀ : E) (Γ : Finset (StandardInnerSpaceEnd r)) (S : Set E) (c : ℝ)
    (hΓ : ∀ g, g ∈ Γ ↔ g ∈ unitary (StandardInnerSpaceEnd r) ∧ R.toFun g e₀ = e₀)
    (hS : ∀ g ∈ unitary (StandardInnerSpaceEnd r), ∀ e ∈ S, R.toFun g e ∈ S ↔ g ∈ Γ)
    (hcpt : IsCompact (S ∩ closedBall e₀ c)) (hc : 0 ≤ c)
    (hbr : ∀ g₁ ∈ unitary (StandardInnerSpaceEnd r), ∀ x₁ ∈ S, ∃ (U : Set E) (k : E → StandardInnerSpaceEnd r), IsOpen U ∧
      R.toFun g₁ x₁ ∈ U ∧ ContDiffOn ℝ ∞ k U ∧ k (R.toFun g₁ x₁) = g₁ ∧
      ∀ e ∈ U, k e ∈ unitary (StandardInnerSpaceEnd r) ∧ R.toFun (star (k e)) e ∈ S)
    (w : StandardInnerSpace r) (hw : ‖w‖ ≤ 1) : EquivariantMultisection R where
  numBranches := Γ.card
  numBranches_pos := Finset.card_pos.2 ⟨1, one_mem hΓ⟩
  values := multisectionOfVector R e₀ Γ S c w
  values_map_eq_map_values := multisectionOfVector_equivariant hΓ hS c w
  exists_smooth_local_branches := exists_smooth_branches_multisectionOfVector hΓ hS hcpt hc hbr w
  norm_le_one_of_mem_values := norm_le_one_of_mem_multisectionOfVector c w hw (fun _ hγ => mem_unitary_of_mem hΓ hγ)

end EquivariantMultisectionSpan

open EquivariantMultisectionSpan in
theorem existsSpanningMultisections_of_existsSmoothSlice [Fact ExistsSmoothSlice] : ExistsSpanningMultisections := by
  intro r E _ _ _ R e₀ hfree
  obtain ⟨δ, Γ, S, hδ, he₀S, -, hΓ, hS, -, hcpt, hbr⟩ := (Fact.out : ExistsSmoothSlice) r E R e₀ hfree
  obtain ⟨w, hw1, hwi⟩ := exists_norm_le_one_linearIndependent_apply (Γ := Γ) (fun _ hγ => mem_unitary_of_mem hΓ hγ) r le_rfl
  have hc0 : 0 < δ / 2 := by linarith
  have hcpt' := hcpt (δ / 2) hc0 (by linarith)
  refine ⟨r, fun i => equivariantMultisectionOfVector R e₀ Γ S (δ / 2) hΓ hS hcpt' hc0.le hbr (w i) (hw1 i),
    orbitTube R (S ∩ ball e₀ (δ / 2)), ?_, ⟨1, Submonoid.one_mem _, e₀, ⟨he₀S, mem_ball_self hc0⟩, by
      rw [R.map_one]; rfl⟩, ?_, ?_⟩
  · rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨g₁, hg₁, x₁, hx₁, rfl⟩
    obtain ⟨U, k, hUo, hmem, hk, hk1, hkU⟩ := hbr g₁ hg₁ x₁ hx₁.1
    have hcont : ContinuousOn (fun e => R.toFun (star (k e)) e) U :=
      ((R.contDiff.continuous.comp_continuousOn
        ((starL' ℝ : StandardInnerSpaceEnd r ≃L[ℝ] StandardInnerSpaceEnd r).continuous.comp_continuousOn hk.continuousOn))).clm_apply
        continuousOn_id
    refine ⟨U ∩ (fun e => R.toFun (star (k e)) e) ⁻¹' ball e₀ (δ / 2), ?_,
      hcont.isOpen_inter_preimage hUo isOpen_ball, hmem, ?_⟩
    · rintro e ⟨heU, heb⟩
      exact ⟨k e, (hkU e heU).1, _, ⟨(hkU e heU).2, heb⟩, (orthogonalRep_apply_star_apply R (hkU e heU).1 e).symm⟩
    · show R.toFun (star (k (R.toFun g₁ x₁))) (R.toFun g₁ x₁) ∈ ball e₀ (δ / 2)
      rw [hk1, orthogonalRep_star_apply_apply R hg₁]; exact hx₁.2
  · rintro g hg _ ⟨g₁, hg₁, x, hx, rfl⟩
    exact ⟨g * g₁, Submonoid.mul_mem _ hg hg₁, x, hx, by rw [R.map_mul]; rfl⟩
  · rintro _ ⟨g, hg, x, hx, rfl⟩ v hv
    have hv' : ∀ i, ∃ γ, γ ∈ Γ ∧ smoothBumpBelowSq (δ / 2) (‖x - e₀‖ ^ 2) • g (γ (w i)) = v i := by
      intro i
      have := hv i
      simp only [equivariantMultisectionOfVector] at this
      rw [multisectionOfVector_orthogonalRep_apply hΓ hS _ _ hg hx.1] at this
      simpa using Multiset.mem_map.1 this
    choose γ hγ hveq using hv'
    set t := smoothBumpBelowSq (δ / 2) (‖x - e₀‖ ^ 2)
    have ht : t ≠ 0 := by
      refine (smoothBumpBelowSq_pos ?_).ne'
      have h1 := mem_ball.1 hx.2
      rw [dist_eq_norm] at h1
      nlinarith [norm_nonneg (x - e₀)]
    have hinj : Function.Injective (t • g) := by
      intro a b hab
      simp only [ContinuousLinearMap.smul_apply] at hab
      have h2 := congrArg (fun y => (star g : StandardInnerSpaceEnd r) y) (smul_right_injective _ ht hab)
      rwa [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply,
        Unitary.star_mul_self_of_mem hg] at h2
    have hvfun : v = fun i => (t • g) (γ i (w i)) := by
      funext i; rw [← hveq i]; rfl
    have hli : LinearIndependent ℝ v := by
      rw [hvfun]
      exact (hwi γ hγ).map' ((t • g : StandardInnerSpaceEnd r) : StandardInnerSpace r →ₗ[ℝ] StandardInnerSpace r) (LinearMap.ker_eq_bot.2 hinj)
    exact hli.span_eq_top_of_card_eq_finrank' (by simp)

instance instFactExistsSpanningMultisections [Fact ExistsSmoothSlice] : Fact ExistsSpanningMultisections := ⟨existsSpanningMultisections_of_existsSmoothSlice⟩

end MonopoleEquations
