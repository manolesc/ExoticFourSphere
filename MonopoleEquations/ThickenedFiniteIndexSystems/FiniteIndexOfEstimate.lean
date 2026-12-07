import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
open scoped Topology NNReal
open Metric Set Topology
noncomputable section
namespace MonopoleEquations
namespace FiniteIndexOfEstimate

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  (T : E →L[ℝ] F) (K : E →L[ℝ] G) (C : ℝ)

theorem isClosedEmbedding_prod_of_norm_le (hC : ∀ x, ‖x‖ ≤ C * (‖T x‖ + ‖K x‖)) :
    IsClosedEmbedding (T.prod K) := by
  have hb : ∀ x, ‖x‖ ≤ (2 * max C 0).toNNReal * ‖T.prod K x‖ := by
    intro x
    have h1 : ‖T x‖ ≤ ‖T.prod K x‖ := by simp
    have h2 : ‖K x‖ ≤ ‖T.prod K x‖ := by simp
    have hm : 0 ≤ max C 0 := le_max_right _ _
    rw [Real.coe_toNNReal _ (by positivity)]
    calc ‖x‖ ≤ C * (‖T x‖ + ‖K x‖) := hC x
      _ ≤ max C 0 * (‖T x‖ + ‖K x‖) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C 0 * (‖T.prod K x‖ + ‖T.prod K x‖) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hm
      _ = 2 * max C 0 * ‖T.prod K x‖ := by ring
  exact (ContinuousLinearMap.antilipschitz_of_bound _ hb).isClosedEmbedding
    (T.prod K).uniformContinuous

theorem finiteDimensional_ker_of_norm_le (hK : IsCompactOperator K) (hC : ∀ x, ‖x‖ ≤ C * (‖T x‖ + ‖K x‖)) :
    FiniteDimensional ℝ T.ker := by
  have he := isClosedEmbedding_prod_of_norm_le T K C hC
  have hι : IsClosedEmbedding (Subtype.val : T.ker → E) :=
    (T.isClosed_ker).isClosedEmbedding_subtypeVal
  have hS : IsCompact (({(0:F)} : Set F) ×ˢ closure (K '' closedBall 0 1)) :=
    isCompact_singleton.prod (hK.isCompact_closure_image_closedBall 1)
  have hc := (he.comp hι).isCompact_preimage hS
  apply FiniteDimensional.of_isCompact_closedBall₀ ℝ one_pos
  refine hc.of_isClosed_subset isClosed_closedBall ?_
  intro x hx
  have hx0 : T x = 0 := x.2
  simp only [mem_preimage, Function.comp_apply, ContinuousLinearMap.prod_apply, mem_prod,
    mem_singleton_iff]
  refine ⟨hx0, subset_closure ⟨x, ?_, rfl⟩⟩
  simpa using hx

theorem exists_pos_le_norm_apply_of_projection_eq_zero (hK : IsCompactOperator K) (hC : ∀ x, ‖x‖ ≤ C * (‖T x‖ + ‖K x‖))
    (P : E →L[ℝ] T.ker) (hP : ∀ x : T.ker, P x = x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, P x = 0 → ‖x‖ = 1 → c ≤ ‖T x‖ := by
  have he := isClosedEmbedding_prod_of_norm_le T K C hC
  have hKc : IsCompact (({(0:F)} : Set F) ×ˢ closure (K '' closedBall 0 1)) :=
    isCompact_singleton.prod (hK.isCompact_closure_image_closedBall 1)
  have hS : IsClosed ({x | P x = 0} ∩ sphere (0:E) 1) :=
    (isClosed_eq P.continuous continuous_const).inter isClosed_sphere
  have hSc := he.isClosedMap _ hS
  have hdisj : ({(0:F)} : Set F) ×ˢ closure (K '' closedBall 0 1) ⊆
      (T.prod K '' ({x | P x = 0} ∩ sphere (0:E) 1))ᶜ := by
    rintro ⟨a, b⟩ ⟨ha, -⟩ ⟨x, ⟨hx1, hx2⟩, hxe⟩
    have ha' : a = 0 := ha
    have hTx : T x = 0 := by
      have := congrArg Prod.fst hxe
      simp only [ContinuousLinearMap.prod_apply] at this
      rw [this, ha']
    have hx0 : x = 0 := by
      have h := hP ⟨x, hTx⟩
      have hx1' : P x = 0 := hx1
      have h2 : P (⟨x, hTx⟩ : T.ker) = P x := rfl
      rw [h2, hx1'] at h
      exact (congrArg Subtype.val h).symm
    simp [hx0] at hx2
  obtain ⟨δ, hδ, hsub⟩ := hKc.exists_cthickening_subset_open hSc.isOpen_compl hdisj
  refine ⟨δ, hδ, fun x hx1 hx2 => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hmem : T.prod K x ∈ cthickening δ (({(0:F)} : Set F) ×ˢ closure (K '' closedBall 0 1)) := by
    apply mem_cthickening_of_dist_le _ ((0:F), K x)
    · exact ⟨rfl, subset_closure ⟨x, by simp [hx2], rfl⟩⟩
    · simp only [Prod.dist_eq, ContinuousLinearMap.prod_apply, dist_self, dist_zero_right]
      simpa using hlt.le
  exact hsub hmem ⟨x, ⟨hx1, by simpa using hx2⟩, rfl⟩

theorem isClosed_range_of_norm_le (hK : IsCompactOperator K) (hC : ∀ x, ‖x‖ ≤ C * (‖T x‖ + ‖K x‖))
    (hfd : FiniteDimensional ℝ T.ker) : IsClosed (T.range : Set F) := by
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional T.ker
  obtain ⟨c, hc, hcb⟩ := exists_pos_le_norm_apply_of_projection_eq_zero T K C hK hC P hP
  have : CompleteSpace P.ker := (P.isClosed_ker).completeSpace_coe
  let T1 : P.ker →L[ℝ] F := T.comp P.ker.subtypeL
  have hb : ∀ x : P.ker, ‖x‖ ≤ (c⁻¹).toNNReal * ‖T1 x‖ := by
    intro x
    rw [Real.coe_toNNReal _ (by positivity)]
    show ‖(x:E)‖ ≤ c⁻¹ * ‖T x‖
    by_cases h0 : (x : E) = 0
    · rw [h0, norm_zero]; positivity
    · have hn : 0 < ‖(x:E)‖ := norm_pos_iff.mpr h0
      have hPx : P (x:E) = 0 := x.2
      have h := hcb (‖(x:E)‖⁻¹ • (x:E)) (by rw [map_smul, hPx, smul_zero])
        (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
      rw [map_smul, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul, le_div_iff₀ hn] at h
      rw [← div_eq_inv_mul, le_div_iff₀ hc]
      linarith [mul_comm c ‖(x:E)‖]
  have hcl := (T1.antilipschitz_of_bound hb).isClosed_range T1.uniformContinuous
  convert hcl using 1
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have hmem : x - (P x : E) ∈ P.ker := by
      show P (x - (P x : E)) = 0
      rw [map_sub, hP, sub_self]
    refine ⟨⟨x - (P x : E), hmem⟩, ?_⟩
    have hz : T (P x : E) = 0 := (P x).2
    show T (x - (P x : E)) = T x
    rw [map_sub, hz, sub_zero]
  · rintro ⟨x, rfl⟩
    exact ⟨(x : E), rfl⟩

end FiniteIndexOfEstimate

theorem kerFiniteRangeClosedOfEstimate_holds : KerFiniteRangeClosedOfEstimate := by
  intro E _ _ _ F _ _ _ G _ _ _ T K C hK hC
  have h := FiniteIndexOfEstimate.finiteDimensional_ker_of_norm_le T K C hK hC
  exact ⟨h, FiniteIndexOfEstimate.isClosed_range_of_norm_le T K C hK hC h⟩

instance instFactKerFiniteRangeClosedOfEstimate : Fact KerFiniteRangeClosedOfEstimate := ⟨kerFiniteRangeClosedOfEstimate_holds⟩

end MonopoleEquations
