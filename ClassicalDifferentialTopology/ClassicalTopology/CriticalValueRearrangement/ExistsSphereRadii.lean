import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.CriticalPointSpheres
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.ExistsAdaptedChart

open scoped Manifold Topology ContDiff
open Set Function Filter Metric

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace GradientSlabData

variable {S : GradientSlabData I M} {b : ℝ} {p q : M}

private lemma exists_pos_lt_sq_lt_sq_le (R g ρ : ℝ) (hR : 0 < R) (hg : 0 < g) (hρ : 0 < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < R ∧ ε ^ 2 < g ∧ ε ^ 2 ≤ ρ := by
  refine ⟨min (R / 2) (min 1 (min (g / 2) ρ)), ?_, ?_, ?_, ?_⟩
  · exact lt_min (by linarith) (lt_min one_pos (lt_min (by linarith) hρ))
  · exact (min_le_left _ _).trans_lt (by linarith)
  all_goals
    have h1 : min (R / 2) (min 1 (min (g / 2) ρ)) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : min (R / 2) (min 1 (min (g / 2) ρ)) ≤ g / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h3 : min (R / 2) (min 1 (min (g / 2) ρ)) ≤ ρ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h0 : 0 ≤ min (R / 2) (min 1 (min (g / 2) ρ)) :=
      le_min (by linarith) (le_min zero_le_one (le_min (by linarith) hρ.le))
  · nlinarith
  · nlinarith

theorem CriticalPointBelowLevel.exists_unstableSphereRadii_of_gap (C : S.CriticalPointBelowLevel p b) {lam : ℕ} (Ψ : S.AdaptedChart p lam)
    (hρ : ∃ ρ > 0, ∀ c, IsCriticalPoint I S.heightFunction c → S.heightFunction c ∉ Ioc (S.heightFunction p) (S.heightFunction p + ρ)) :
    ∃ R ε, Ψ.UnstableSphereRadii b R ε := by
  obtain ⟨R, hR, hball⟩ := Ψ.exists_closedBall_subset_target
  obtain ⟨ρ, hρ0, hρc⟩ := hρ
  obtain ⟨ε, hε, hεR, hεb, hερ⟩ := exists_pos_lt_sq_lt_sq_le R (b - S.heightFunction p) ρ hR (by linarith [C.value_lt_level]) hρ0
  refine ⟨R, ε, ⟨hε, hεR, hball, by linarith, ?_⟩⟩
  refine RegularInteriorLevel.of_forall_heightFunction_ne ⟨?_, ?_⟩ fun z hz hFz => hρc z hz ⟨?_, ?_⟩
  · linarith [C.heightFunction_mem_Ioo.1, sq_nonneg ε]
  · linarith [C.level_mem_Ioo.2]
  · rw [hFz]; nlinarith
  · rw [hFz]; linarith

theorem CriticalPointAboveLevel.exists_stableSphereRadii_of_gap (A : S.CriticalPointAboveLevel q b) {lam : ℕ} (Ψ' : S.AdaptedChart q lam)
    (hρ : ∃ ρ > 0, ∀ c, IsCriticalPoint I S.heightFunction c → S.heightFunction c ∉ Ico (S.heightFunction q - ρ) (S.heightFunction q)) :
    ∃ R ε, Ψ'.StableSphereRadii b R ε := by
  obtain ⟨R, hR, hball⟩ := Ψ'.exists_closedBall_subset_target
  obtain ⟨ρ, hρ0, hρc⟩ := hρ
  obtain ⟨ε, hε, hεR, hεb, hερ⟩ := exists_pos_lt_sq_lt_sq_le R (S.heightFunction q - b) ρ hR (by linarith [A.level_lt_value]) hρ0
  refine ⟨R, ε, ⟨hε, hεR, hball, by linarith, ?_⟩⟩
  refine RegularInteriorLevel.of_forall_heightFunction_ne ⟨?_, ?_⟩ fun z hz hFz => hρc z hz ⟨?_, ?_⟩
  · linarith [A.level_mem_Ioo.1]
  · linarith [A.heightFunction_mem_Ioo.2, sq_nonneg ε]
  · rw [hFz]; linarith
  · rw [hFz]; nlinarith

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem exists_criticalValue_gap_above (hfin : {c : M | IsCriticalPoint I S.heightFunction c ∧ S.heightFunction c ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)}.Finite)
    (hp : S.heightFunction p ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)) :
    ∃ ρ > 0, ∀ c, IsCriticalPoint I S.heightFunction c → S.heightFunction c ∉ Ioc (S.heightFunction p) (S.heightFunction p + ρ) := by
  set V : Set ℝ := (fun c => S.heightFunction c - S.heightFunction p) '' {c | IsCriticalPoint I S.heightFunction c ∧ S.heightFunction c ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) ∧ S.heightFunction p < S.heightFunction c}
  have hVfin : V.Finite := (hfin.subset fun c hc => ⟨hc.1, hc.2.1⟩).image _
  have hVpos : ∀ v ∈ V, 0 < v := by rintro _ ⟨c, hc, rfl⟩; linarith [hc.2.2]
  obtain ⟨ρ, hρ, hρV, hρw⟩ : ∃ ρ > 0, (∀ v ∈ V, ρ < v) ∧ S.heightFunction p + ρ < S.upper - S.margin := by
    have hw : 0 < S.upper - S.margin - S.heightFunction p := by linarith [hp.2]
    by_cases hne : V.Nonempty
    · obtain ⟨m, hmV, hm⟩ := hVfin.exists_minimal hne
      have hm0 : 0 < m := hVpos m hmV
      refine ⟨min m (S.upper - S.margin - S.heightFunction p) / 2, by positivity, fun v hv => ?_, by linarith [min_le_right m (S.upper - S.margin - S.heightFunction p)]⟩
      have : m ≤ v := not_lt.1 fun hlt => lt_irrefl _ (lt_of_lt_of_le hlt (hm hv hlt.le))
      linarith [min_le_left m (S.upper - S.margin - S.heightFunction p)]
    · exact ⟨(S.upper - S.margin - S.heightFunction p) / 2, by positivity, fun v hv => absurd ⟨v, hv⟩ hne, by linarith⟩
  refine ⟨ρ, hρ, fun c hc hmem => ?_⟩
  have hcw : S.heightFunction c ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) := ⟨hp.1.trans hmem.1, hmem.2.trans_lt hρw⟩
  have hv : S.heightFunction c - S.heightFunction p ∈ V := ⟨c, ⟨hc, hcw, hmem.1⟩, rfl⟩
  linarith [hρV _ hv, hmem.2]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem exists_criticalValue_gap_below (hfin : {c : M | IsCriticalPoint I S.heightFunction c ∧ S.heightFunction c ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)}.Finite)
    (hq : S.heightFunction q ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)) :
    ∃ ρ > 0, ∀ c, IsCriticalPoint I S.heightFunction c → S.heightFunction c ∉ Ico (S.heightFunction q - ρ) (S.heightFunction q) := by
  set V : Set ℝ := (fun c => S.heightFunction q - S.heightFunction c) '' {c | IsCriticalPoint I S.heightFunction c ∧ S.heightFunction c ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) ∧ S.heightFunction c < S.heightFunction q}
  have hVfin : V.Finite := (hfin.subset fun c hc => ⟨hc.1, hc.2.1⟩).image _
  have hVpos : ∀ v ∈ V, 0 < v := by rintro _ ⟨c, hc, rfl⟩; linarith [hc.2.2]
  obtain ⟨ρ, hρ, hρV, hρw⟩ : ∃ ρ > 0, (∀ v ∈ V, ρ < v) ∧ S.lower + S.margin < S.heightFunction q - ρ := by
    have hw : 0 < S.heightFunction q - (S.lower + S.margin) := by linarith [hq.1]
    by_cases hne : V.Nonempty
    · obtain ⟨m, hmV, hm⟩ := hVfin.exists_minimal hne
      have hm0 : 0 < m := hVpos m hmV
      refine ⟨min m (S.heightFunction q - (S.lower + S.margin)) / 2, by positivity, fun v hv => ?_, by linarith [min_le_right m (S.heightFunction q - (S.lower + S.margin))]⟩
      have : m ≤ v := not_lt.1 fun hlt => lt_irrefl _ (lt_of_lt_of_le hlt (hm hv hlt.le))
      linarith [min_le_left m (S.heightFunction q - (S.lower + S.margin))]
    · exact ⟨(S.heightFunction q - (S.lower + S.margin)) / 2, by positivity, fun v hv => absurd ⟨v, hv⟩ hne, by linarith⟩
  refine ⟨ρ, hρ, fun c hc hmem => ?_⟩
  have hcw : S.heightFunction c ∈ Ioo (S.lower + S.margin) (S.upper - S.margin) := ⟨hρw.trans_le hmem.1, hmem.2.trans hq.2⟩
  have hv : S.heightFunction q - S.heightFunction c ∈ V := ⟨c, ⟨hc, hcw, hmem.2⟩, rfl⟩
  linarith [hρV _ hv, hmem.1]

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem finite_criticalPoints_slab (S : GradientSlabData I M) : {c : M | IsCriticalPoint I S.heightFunction c ∧ S.heightFunction c ∈ Icc S.lower S.upper}.Finite := by
  have hcl : IsClosed {c : M | IsCriticalPoint I S.heightFunction c} := isClosed_setOf_isCriticalPoint (S.contMDiff_heightFunction.of_le (by simp))
  have hc : IsCompact {c : M | IsCriticalPoint I S.heightFunction c ∧ S.heightFunction c ∈ Icc S.lower S.upper} := by
    have : {c : M | IsCriticalPoint I S.heightFunction c ∧ S.heightFunction c ∈ Icc S.lower S.upper} = S.heightFunction ⁻¹' Icc S.lower S.upper ∩ {c | IsCriticalPoint I S.heightFunction c} := by
      ext c; simp only [mem_setOf_eq, mem_inter_iff, mem_preimage]; exact and_comm
    rw [this]; exact S.isCompact_preimage_Icc.inter_right hcl
  obtain ⟨t, -, ht⟩ := hc.elim_nhds_subcover (fun x => {y | y ≠ x → ¬ IsCriticalPoint I S.heightFunction y})
    fun x hx => S.isGradientLike.eventually_not_isCriticalPoint_of_ne hx.1
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (ht hy)
  have : y = x := by
    by_contra hne
    exact hyx hne hy.1
  rw [Finset.mem_coe, this]; exact hxt

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
theorem finite_criticalPoints_innerWindow (S : GradientSlabData I M)
    (hfin : {c : M | IsCriticalPoint I S.heightFunction c ∧ S.heightFunction c ∈ Icc S.lower S.upper}.Finite) :
    {c : M | IsCriticalPoint I S.heightFunction c ∧ S.heightFunction c ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)}.Finite :=
  hfin.subset fun c hc => ⟨hc.1, ⟨by linarith [hc.2.1, S.margin_pos], by linarith [hc.2.2, S.margin_pos]⟩⟩

theorem CriticalPointBelowLevel.exists_unstableSphereRadii (C : S.CriticalPointBelowLevel p b) {lam : ℕ} (Ψ : S.AdaptedChart p lam) :
    ∃ R ε, Ψ.UnstableSphereRadii b R ε :=
  C.exists_unstableSphereRadii_of_gap Ψ (exists_criticalValue_gap_above (S.finite_criticalPoints_innerWindow S.finite_criticalPoints_slab) C.heightFunction_mem_Ioo)

theorem CriticalPointAboveLevel.exists_stableSphereRadii (A : S.CriticalPointAboveLevel q b) {lam : ℕ} (Ψ' : S.AdaptedChart q lam) :
    ∃ R ε, Ψ'.StableSphereRadii b R ε :=
  A.exists_stableSphereRadii_of_gap Ψ' (exists_criticalValue_gap_below (S.finite_criticalPoints_innerWindow S.finite_criticalPoints_slab) A.heightFunction_mem_Ioo)

end GradientSlabData

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
