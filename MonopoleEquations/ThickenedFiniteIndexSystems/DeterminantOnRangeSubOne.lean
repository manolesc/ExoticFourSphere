import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
open scoped Topology
open Filter
noncomputable section
namespace MonopoleEquations.FiniteRankDeterminantSign

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mapsTo_of_apply_sub_self_mem {S : E →L[ℝ] E} {V : Submodule ℝ E} (hV : ∀ x, S x - x ∈ V) :
    ∀ x ∈ V, (S : E →ₗ[ℝ] E) x ∈ V := fun x hx => by
  simpa using V.add_mem (hV x) hx

theorem det_restrict_eq_of_le (S : E →L[ℝ] E) (V W : Submodule ℝ E) [FiniteDimensional ℝ W] (hVW : V ≤ W)
    (hV : ∀ x, S x - x ∈ V) (h : ∀ x ∈ V, (S : E →ₗ[ℝ] E) x ∈ V)
    (h' : ∀ x ∈ W, (S : E →ₗ[ℝ] E) x ∈ W) :
    LinearMap.det ((S : E →ₗ[ℝ] E).restrict h') = LinearMap.det ((S : E →ₗ[ℝ] E).restrict h) := by
  set e := (S : E →ₗ[ℝ] E).restrict h' with he
  have hc : V.submoduleOf W ≤ (V.submoduleOf W).comap e := fun x hx => h x hx
  rw [LinearMap.det_eq_det_mul_det (V.submoduleOf W) e hc]
  have h1 : (V.submoduleOf W).mapQ (V.submoduleOf W) e hc = LinearMap.id := by
    refine Submodule.linearMap_qext _ ?_
    ext x
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.id_apply]
    exact (Submodule.Quotient.eq _).2 (hV x)
  rw [h1, LinearMap.det_id, mul_one,
    ← LinearMap.det_conj (e.restrict hc) (Submodule.submoduleOfEquivOfLe hVW)]
  congr 1

def detOnRangeSubOne (S : E →L[ℝ] E) : ℝ :=
  LinearMap.det ((S : E →ₗ[ℝ] E).restrict (mapsTo_of_apply_sub_self_mem (S := S) (V := (S - 1).range) fun x => ⟨x, rfl⟩))

theorem detOnRangeSubOne_eq_det_restrict (S : E →L[ℝ] E) (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (hV : ∀ x, S x - x ∈ V) (h : ∀ x ∈ V, (S : E →ₗ[ℝ] E) x ∈ V) :
    detOnRangeSubOne S = LinearMap.det ((S : E →ₗ[ℝ] E).restrict h) :=
  (det_restrict_eq_of_le S (S - 1).range V (by rintro _ ⟨x, rfl⟩; exact hV x) (fun x => ⟨x, rfl⟩) _ h).symm

theorem isFiniteRank_sub_one_of_apply_sub_self_mem {S : E →L[ℝ] E} (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (hV : ∀ x, S x - x ∈ V) : IsFiniteRank (S - 1) :=
  Submodule.finiteDimensional_of_le (S₂ := V) (by rintro _ ⟨x, rfl⟩; exact hV x)

theorem detOnRangeSubOne_ne_zero {S : E →L[ℝ] E} (hS : S.IsInvertible) (hf : IsFiniteRank (S - 1)) : detOnRangeSubOne S ≠ 0 := by
  have : FiniteDimensional ℝ (S - 1).range := hf
  intro h0
  have := (LinearMap.det_eq_zero_iff_ker_ne_bot).1 h0
  apply this
  rw [LinearMap.ker_eq_bot']
  intro x hx
  ext
  apply hS.injective
  rw [Submodule.coe_zero, map_zero]
  exact congrArg Subtype.val hx

theorem detOnRangeSubOne_pos_of_segment_isInvertible {S₀ S₁ : E →L[ℝ] E} (h₀ : IsFiniteRank (S₀ - 1)) (h₁ : IsFiniteRank (S₁ - 1))
    (hi : ∀ S ∈ segment ℝ S₀ S₁, S.IsInvertible) (hp : 0 < detOnRangeSubOne S₀) : 0 < detOnRangeSubOne S₁ := by
  have : FiniteDimensional ℝ (S₀ - 1).range := h₀
  have : FiniteDimensional ℝ (S₁ - 1).range := h₁
  set V : Submodule ℝ E := (S₀ - 1).range ⊔ (S₁ - 1).range
  have v₀ : ∀ x, S₀ x - x ∈ V := fun x => Submodule.mem_sup_left ⟨x, rfl⟩
  have v₁ : ∀ x, S₁ x - x ∈ V := fun x => Submodule.mem_sup_right ⟨x, rfl⟩
  have vt : ∀ (t : ℝ) x, (S₀ + t • (S₁ - S₀)) x - x ∈ V := fun t x => by
    have := V.add_mem (v₀ x) (V.smul_mem t (V.sub_mem (v₁ x) (v₀ x)))
    convert this using 1
    simp only [add_apply, smul_apply,
      sub_apply]
    module
  let A₀ : V →L[ℝ] V := LinearMap.toContinuousLinearMap ((S₀ : E →ₗ[ℝ] E).restrict (mapsTo_of_apply_sub_self_mem v₀))
  let A₁ : V →L[ℝ] V := LinearMap.toContinuousLinearMap ((S₁ : E →ₗ[ℝ] E).restrict (mapsTo_of_apply_sub_self_mem v₁))
  have key : ∀ t : ℝ, detOnRangeSubOne (S₀ + t • (S₁ - S₀)) = (A₀ + t • (A₁ - A₀)).det := fun t => by
    rw [detOnRangeSubOne_eq_det_restrict _ V (vt t) (mapsTo_of_apply_sub_self_mem (vt t))]
    rfl
  have hc : Continuous fun t : ℝ => detOnRangeSubOne (S₀ + t • (S₁ - S₀)) := by
    simp only [key]
    exact ContinuousLinearMap.continuous_det.comp (by fun_prop)
  by_contra hn
  push Not at hn
  have := intermediate_value_Icc' (zero_le_one (α := ℝ)) hc.continuousOn
  obtain ⟨t, ht, h0⟩ := this (a := 0) (by simp [hn, hp.le])
  refine detOnRangeSubOne_ne_zero (hi _ ?_) (isFiniteRank_sub_one_of_apply_sub_self_mem V (vt t)) h0
  rw [segment_eq_image']
  exact ⟨t, ht, rfl⟩

theorem isInvertible_iff_isUnit (S : E →L[ℝ] E) : S.IsInvertible ↔ IsUnit S := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨(ContinuousLinearEquiv.unitsEquiv ℝ E).symm e, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ E u, rfl⟩

theorem eventually_detOnRangeSubOne_pos_or_neg [CompleteSpace E] {T : E →L[ℝ] E} (hT : T.IsInvertible) :
    (∀ᶠ S in 𝓝 T, IsFiniteRank (S - 1) → 0 < detOnRangeSubOne S) ∨ (∀ᶠ S in 𝓝 T, IsFiniteRank (S - 1) → detOnRangeSubOne S < 0) := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (Units.isOpen (R := E →L[ℝ] E)) T ((isInvertible_iff_isUnit T).1 hT)
  by_cases h : ∃ S₀ ∈ Metric.ball T ε, IsFiniteRank (S₀ - 1) ∧ 0 < detOnRangeSubOne S₀
  · obtain ⟨S₀, hb₀, hf₀, hp⟩ := h
    left
    filter_upwards [Metric.ball_mem_nhds T hε] with S hS hf
    exact detOnRangeSubOne_pos_of_segment_isInvertible hf₀ hf (fun U hU => (isInvertible_iff_isUnit U).2
      (hb ((convex_ball T ε).segment_subset hb₀ hS hU))) hp
  · push Not at h
    right
    filter_upwards [Metric.ball_mem_nhds T hε] with S hS hf
    exact lt_of_le_of_ne (h S hS hf) (detOnRangeSubOne_ne_zero ((isInvertible_iff_isUnit S).2 (hb hS)) hf)

theorem frequently_isFiniteRank_sub_one {T : E →L[ℝ] E} (hT : IsFiniteRankLimit (T - 1)) : ∃ᶠ S in 𝓝 T, IsFiniteRank (S - 1) := by
  have h1 : ∃ᶠ K in 𝓝 (T - 1), IsFiniteRank K := mem_closure_iff_frequently.1 hT
  have h2 : Tendsto (fun K : E →L[ℝ] E => K + 1) (𝓝 (T - 1)) (𝓝 T) := by
    have : Continuous fun K : E →L[ℝ] E => K + 1 := by fun_prop
    simpa using this.tendsto (T - 1)
  exact h2.frequently (by simpa using h1)

theorem detOnRangeSubOne_pos_of_joinedIn [CompleteSpace E] {T : E →L[ℝ] E} (hJ : JoinedIn (invertibleCompactPerturbations E) 1 T)
    (hf : IsFiniteRank (T - 1)) : 0 < detOnRangeSubOne T := by
  by_contra hn
  have hpre : IsPreconnected (pathComponentIn (invertibleCompactPerturbations E) 1) :=
    (isPathConnected_pathComponentIn hJ.source_mem).isConnected.isPreconnected
  have hsub : pathComponentIn (invertibleCompactPerturbations E) 1 ⊆ invertibleCompactPerturbations E := pathComponentIn_subset
  have hd1 : detOnRangeSubOne (1 : E →L[ℝ] E) = 1 := by
    rw [detOnRangeSubOne_eq_det_restrict 1 ⊥ (by simp) (by simp)]
    exact LinearMap.det_eq_one_of_subsingleton _
  have hf1 : IsFiniteRank ((1 : E →L[ℝ] E) - 1) := isFiniteRank_sub_one_of_apply_sub_self_mem ⊥ (by simp)
  obtain ⟨U, hU, hp, hm⟩ := hpre {T | ∀ᶠ S in 𝓝 T, IsFiniteRank (S - 1) → 0 < detOnRangeSubOne S}
    {T | ∀ᶠ S in 𝓝 T, IsFiniteRank (S - 1) → detOnRangeSubOne S < 0} isOpen_setOfPred_eventually_nhds
    isOpen_setOfPred_eventually_nhds (fun U hU => eventually_detOnRangeSubOne_pos_or_neg (hsub hU).1)
    ⟨1, mem_pathComponentIn_self hJ.source_mem, (eventually_detOnRangeSubOne_pos_or_neg hJ.source_mem.1).resolve_right
      fun h => by have := h.self_of_nhds hf1; rw [hd1] at this; linarith⟩
    ⟨T, hJ, (eventually_detOnRangeSubOne_pos_or_neg hJ.target_mem.1).resolve_left fun h => hn (h.self_of_nhds hf)⟩
  obtain ⟨S, h1, h2, h3⟩ := ((frequently_isFiniteRank_sub_one (hsub hU).2).and_eventually (Eventually.and hp hm)).exists
  linarith [h2 h1, h3 h1]

end MonopoleEquations.FiniteRankDeterminantSign
