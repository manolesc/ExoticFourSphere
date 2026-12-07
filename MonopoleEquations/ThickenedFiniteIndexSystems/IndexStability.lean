import MonopoleEquations.ThickenedFiniteIndexSystems.StabilizationFiniteIndex

open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace FiniteIndexStability
open Module ContinuousLinearMap

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem stabilization_eq_inl_comp_comp_fst (S : E →L[ℝ] F) (m n : ℕ) :
    stabilization S m n = (inl ℝ F (RealCoordinateSpace n)) ∘L S ∘L (fst ℝ E (RealCoordinateSpace m)) := by
  ext p <;> simp [stabilization]

theorem eventually_isFiniteIndex_and_index_eq (hC : ApproximableIsClosedIdeal) (hP : FiniteIndexParametrixCriterion) (hI : IndexCalculus) (T : E →L[ℝ] F) (hT : IsFiniteIndex T) :
    ∀ᶠ S in 𝓝 T, IsFiniteIndex S ∧ index S = index T := by
  set k := index T with hk
  obtain ⟨hs, hsi⟩ := (hI E F T).2.2.2.1 hT (-k).toNat k.toNat
  have hkk := Int.toNat_sub_toNat_neg k
  have h0 : index (stabilization T (-k).toNat k.toNat) = 0 := by rw [hsi]; omega
  obtain ⟨K, hK, hinv⟩ := (hI _ _ (stabilization T (-k).toNat k.toNat)).2.2.1 hs h0
  have hopen : IsOpen {X : (E × RealCoordinateSpace (-k).toNat) →L[ℝ] (F × RealCoordinateSpace k.toNat) | X.IsInvertible} := by
    have : {X : (E × RealCoordinateSpace (-k).toNat) →L[ℝ] (F × RealCoordinateSpace k.toNat) | X.IsInvertible} =
        Set.range ((↑) : ((E × RealCoordinateSpace (-k).toNat) ≃L[ℝ] (F × RealCoordinateSpace k.toNat)) → _) := by
      ext X; rfl
    rw [this]; exact ContinuousLinearEquiv.isOpen
  have hcont : Continuous (fun S : E →L[ℝ] F => stabilization S (-k).toNat k.toNat + K) := by
    simp only [stabilization_eq_inl_comp_comp_fst]
    exact (continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).add
      continuous_const
  have hev : ∀ᶠ S in 𝓝 T, (stabilization S (-k).toNat k.toNat + K).IsInvertible :=
    hcont.continuousAt.preimage_mem_nhds (hopen.mem_nhds hinv)
  filter_upwards [hev] with S hS
  have h1 := isFiniteIndex_sub_and_index_eq_zero_of_isInvertible hC hP hI _ K hS hK
  simp only [add_sub_cancel_right] at h1
  have hFS := isFiniteIndex_of_isFiniteIndex_stabilization hC hP S _ _ h1.1
  obtain ⟨-, h2⟩ := (hI E F S).2.2.2.1 hFS (-k).toNat k.toNat
  refine ⟨hFS, ?_⟩
  omega

theorem index_eq_of_continuousOn_path (hC : ApproximableIsClosedIdeal) (hP : FiniteIndexParametrixCriterion) (hI : IndexCalculus) (R : ℝ → E →L[ℝ] F)
    (hR : ContinuousOn R (Set.Icc 0 1)) (hF : ∀ t ∈ Set.Icc (0:ℝ) 1, IsFiniteIndex (R t)) :
    index (R 1) = index (R 0) := by
  have hc : ContinuousOn (fun t => index (R t)) (Set.Icc 0 1) := by
    intro t ht
    rw [ContinuousWithinAt, nhds_discrete, Filter.tendsto_pure]
    exact ((hR t ht).tendsto.eventually (eventually_isFiniteIndex_and_index_eq hC hP hI (R t) (hF t ht))).mono
      fun s hs => hs.2
  exact isPreconnected_Icc.constant hc (by norm_num) (by norm_num)

theorem isFiniteIndex_add_and_index_add_of_isCompactOperator (hC : ApproximableIsClosedIdeal) (hP : FiniteIndexParametrixCriterion) (hI : IndexCalculus) (T : E →L[ℝ] F) (hT : IsFiniteIndex T)
    (K : E →L[ℝ] F) (hK : IsCompactOperator K) : IsFiniteIndex (T + K) ∧ index (T + K) = index T := by
  obtain ⟨S0, h1, h2, -⟩ := (hP E F T).1 hT
  have hfr : ∀ s : ℝ, IsFiniteIndex (T + s • K) := by
    intro s
    have e1 : S0 ∘L (T + s • K) - 1 = (S0 ∘L T - 1) + s • (S0 ∘L K) := by
      ext x; simp; abel
    have e2 : (T + s • K) ∘L S0 - 1 = (T ∘L S0 - 1) + s • (K ∘L S0) := by
      ext x; simp; abel
    have hK1 : IsCompactOperator (S0 ∘L K) := hK.clm_comp S0
    have hK2 : IsCompactOperator (K ∘L S0) := hK.comp_clm S0
    refine (hP E F (T + s • K)).2 S0 S0 ?_ ?_
    · rw [e1]; exact (isCompactOperator_of_isFiniteRank hC _ h1).add (hK1.smul s)
    · rw [e2]; exact (isCompactOperator_of_isFiniteRank hC _ h2).add (hK2.smul s)
  have := index_eq_of_continuousOn_path hC hP hI (fun s => T + s • K)
    ((continuous_const.add (continuous_id.smul continuous_const)).continuousOn)
    (fun t _ => hfr t)
  simp only [one_smul, zero_smul, add_zero] at this
  exact ⟨by simpa using hfr 1, this⟩

end FiniteIndexStability

theorem indexStability_holds [Fact ApproximableIsClosedIdeal] [Fact FiniteIndexParametrixCriterion] [Fact IndexCalculus] : IndexStability := by
  intro E _ _ _ F _ _ _ T hT
  have hC : ApproximableIsClosedIdeal := Fact.out
  have hP : FiniteIndexParametrixCriterion := Fact.out
  have hI : IndexCalculus := Fact.out
  exact ⟨FiniteIndexStability.eventually_isFiniteIndex_and_index_eq hC hP hI T hT, fun K hK => FiniteIndexStability.isFiniteIndex_add_and_index_add_of_isCompactOperator hC hP hI T hT K hK,
    fun R hR hF => FiniteIndexStability.index_eq_of_continuousOn_path hC hP hI R hR hF⟩

instance instFactIndexStability [Fact ApproximableIsClosedIdeal] [Fact FiniteIndexParametrixCriterion]
    [Fact IndexCalculus] : Fact IndexStability := ⟨indexStability_holds⟩

end MonopoleEquations
