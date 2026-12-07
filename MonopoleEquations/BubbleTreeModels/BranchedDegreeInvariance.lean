import MonopoleEquations.BubbleTreeModels.StabilizedSection
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations.ChartDeterminantStabilization

variable {r : ℕ} {Y : Type} [TopologicalSpace Y] {K : FibredBundleSection r Y}
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {L : ℕ}

theorem sliceZeros_subset_perturbedZeros (M : K.Multisection) (hM : ∀ i y, K.time y = 0 ∨ K.time y = 1 → ∀ v ∈ M.values i y, v = 0)
    {a : ℝ} (ha : a = 0 ∨ a = 1) : K.sliceZeros a ⊆ M.perturbedZeros := by
  rintro y ⟨h1, h2⟩
  have hy := mem_chart_chartIndex_source K y
  obtain ⟨U, b, -, h3, -, -, h5⟩ := M.exists_smooth_branches _ _ ((K.chart _).map_source hy)
  have h6 := h5 _ h3
  rw [(K.chart _).left_inv hy] at h6
  have h7 : b ⟨0, M.branchCount_pos⟩ (K.chart (K.chartIndexAt y) y) ∈ M.values (K.chartIndexAt y) y := by
    rw [h6]; exact Multiset.mem_map.2 ⟨⟨0, M.branchCount_pos⟩, by simp, rfl⟩
  refine ⟨?_, _, h7, ?_⟩
  · rw [h1]; rcases ha with rfl | rfl <;> simp
  · rw [h2, hM _ _ (h1 ▸ ha) _ h7, add_zero]

namespace EmbeddingIntoTrivial
variable (S : EmbeddingIntoTrivial K G) [FiniteDimensional ℝ G] (hB : ChartIndependentSignAndContinuity) (e : (StandardInnerSpace r × G) ≃L[ℝ] StandardInnerSpace L)
  (p0 : S.ComplementTotalSpace)

theorem mem_stabilizedBundleSection_sliceZeros_iff (a : ℝ) (p : S.ComplementTotalSpace) :
    p ∈ (S.stabilizedBundleSection hB e p0).sliceZeros a ↔ p.1.1 ∈ K.sliceZeros a ∧ p.1.2 = 0 := by
  have := S.stabilizedSection_add_embedding_eq_zero_iff e p 0
  simp only [map_zero, add_zero, Prod.mk_zero_zero] at this
  change (K.time p.1.1 = a ∧ e (S.stabilizedSection p) = 0) ↔ _
  rw [this, ← and_assoc]; rfl

theorem bijOn_sliceZeros (a : ℝ) (ha : K.sliceZeros a ⊆ S.region) :
    BijOn (fun p : S.ComplementTotalSpace => p.1.1) ((S.stabilizedBundleSection hB e p0).sliceZeros a) (K.sliceZeros a) := by
  refine ⟨fun p hp => ((S.mem_stabilizedBundleSection_sliceZeros_iff hB e p0 a p).1 hp).1, fun p hp q hq h => ?_, fun y hy => ?_⟩
  · exact Subtype.ext (Prod.ext h (((S.mem_stabilizedBundleSection_sliceZeros_iff hB e p0 a p).1 hp).2.trans
      ((S.mem_stabilizedBundleSection_sliceZeros_iff hB e p0 a q).1 hq).2.symm))
  · exact ⟨⟨(y, 0), ha hy, fun i _ => map_zero _⟩, (S.mem_stabilizedBundleSection_sliceZeros_iff hB e p0 a _).2 ⟨hy, rfl⟩, rfl⟩

theorem sign_sliceDetFDeriv_stabilizedBundleSection (a : ℝ) (p : S.ComplementTotalSpace) (hp : p ∈ (S.stabilizedBundleSection hB e p0).sliceZeros a) :
    SignType.sign ((S.stabilizedBundleSection hB e p0).sliceDetFDeriv ((S.stabilizedBundleSection hB e p0).chartIndexAt p) p) =
      SignType.sign (K.sliceDetFDeriv (K.chartIndexAt p.1.1) p.1.1) := by
  obtain ⟨h1, h2⟩ := (S.mem_stabilizedBundleSection_sliceZeros_iff hB e p0 a p).1 hp
  have hi : p.1.1 ∈ (K.chart ((S.stabilizedBundleSection hB e p0).chartIndexAt p)).source := mem_chart_chartIndex_source (S.stabilizedBundleSection hB e p0) p
  have hs : K.localSection ((S.stabilizedBundleSection hB e p0).chartIndexAt p) p.1.1 = 0 := by
    rw [K.localSection_eq_transition_apply _ _ _ ⟨hi, mem_chart_chartIndex_source K _⟩, h1.2, map_zero]
  rw [S.sliceDetFDeriv_stabilizedBundleSection_eq hB e p0 _ p hi hs h2]
  exact (hB r Y K).2.2.2.1 _ _ _ ⟨hi, mem_chart_chartIndex_source K _⟩ hs

theorem count_stabilizedBundleSection_eq (a : ℝ) (ha : K.sliceZeros a ⊆ S.region) : (S.stabilizedBundleSection hB e p0).signedZeroCount a = K.signedZeroCount a :=
  finsum_mem_eq_of_bijOn _ (S.bijOn_sliceZeros hB e p0 a ha) fun p hp => by rw [S.sign_sliceDetFDeriv_stabilizedBundleSection hB e p0 a p hp]

theorem regular_stabilizedBundleSection (a : ℝ) (ha : K.sliceZeros a ⊆ S.region) (h : K.IsRegularSlice a) : (S.stabilizedBundleSection hB e p0).IsRegularSlice a := by
  have hb := S.bijOn_sliceZeros hB e p0 a ha
  refine ⟨Finite.of_injOn hb.mapsTo hb.injOn h.1, fun p hp h0 => ?_⟩
  have := S.sign_sliceDetFDeriv_stabilizedBundleSection hB e p0 a p hp
  rw [h0, sign_zero, eq_comm, sign_eq_zero_iff] at this
  exact h.2 _ (hb.mapsTo hp) this

theorem isCompact_stabilizedMultisection_perturbedZeros (M : K.Multisection) (hM : IsCompact M.perturbedZeros) (hO : M.perturbedZeros ⊆ S.region) :
    IsCompact (S.stabilizedMultisection hB e p0 M).perturbedZeros := by
  rw [Subtype.isCompact_iff]
  convert hM.image (f := fun y => ((y, 0) : Y × StandardInnerSpace r × G)) (by fun_prop) using 1
  ext q
  constructor
  · rintro ⟨p, ⟨h1, v, h2, h3⟩, rfl⟩
    obtain ⟨w, h4, rfl⟩ := Multiset.mem_map.1 h2
    obtain ⟨h5, h6⟩ := (S.stabilizedSection_add_embedding_eq_zero_iff e p w).1 h3
    exact ⟨p.1.1, ⟨h1, w, h4, h5⟩, Prod.ext rfl h6.symm⟩
  · rintro ⟨y, ⟨h1, w, h2, h3⟩, rfl⟩
    refine ⟨⟨(y, 0), hO ⟨h1, w, h2, h3⟩, fun i _ => map_zero _⟩,
      ⟨h1, _, Multiset.mem_map.2 ⟨w, h2, rfl⟩, (S.stabilizedSection_add_embedding_eq_zero_iff e _ w).2 ⟨h3, rfl⟩⟩, rfl⟩

end EmbeddingIntoTrivial
end MonopoleEquations.ChartDeterminantStabilization

namespace MonopoleEquations
open ChartDeterminantStabilization

theorem branchedDegreeInvariance_of_trivialBundle [Fact ChartIndependentSignAndContinuity] [Fact ExistsSmoothPartitionOfUnity] [Fact BranchedDegreeInvarianceTrivialBundle] : BranchedDegreeInvariance := by
  intro r Y _ _ K M hM h01 hr0 hr1
  have hB : ChartIndependentSignAndContinuity := Fact.out
  obtain ⟨n, S, hS⟩ := exists_embeddingIntoTrivial_of_isCompact hB Fact.out K M.perturbedZeros hM
  have z0 := (sliceZeros_subset_perturbedZeros M h01 (Or.inl rfl)).trans hS
  have z1 := (sliceZeros_subset_perturbedZeros M h01 (Or.inr rfl)).trans hS
  rcases S.region.eq_empty_or_nonempty with h | ⟨y0, hy0⟩
  · rw [h, subset_empty_iff] at z0 z1
    simp [FibredBundleSection.signedZeroCount, z0, z1]
  let p0 : S.ComplementTotalSpace := ⟨(y0, 0), hy0, fun i _ => map_zero _⟩
  let e : (StandardInnerSpace r × (Fin n → StandardInnerSpace r)) ≃L[ℝ] StandardInnerSpace (Module.finrank ℝ (StandardInnerSpace r × (Fin n → StandardInnerSpace r))) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp only [finrank_euclideanSpace, Fintype.card_fin])
  rw [← S.count_stabilizedBundleSection_eq hB e p0 0 z0, ← S.count_stabilizedBundleSection_eq hB e p0 1 z1]
  refine (Fact.out : BranchedDegreeInvarianceTrivialBundle) _ _ (S.stabilizedBundleSection hB e p0) (fun _ _ _ => rfl) (S.stabilizedMultisection hB e p0 M)
    (S.isCompact_stabilizedMultisection_perturbedZeros hB e p0 M hM hS) (fun i p hp v hv => ?_) (S.regular_stabilizedBundleSection hB e p0 0 z0 hr0)
    (S.regular_stabilizedBundleSection hB e p0 1 z1 hr1)
  obtain ⟨w, h4, rfl⟩ := Multiset.mem_map.1 hv
  rw [h01 _ _ hp w h4]
  simp

instance instFactBranchedDegreeInvariance [Fact ChartIndependentSignAndContinuity] [Fact ExistsSmoothPartitionOfUnity] [Fact BranchedDegreeInvarianceTrivialBundle] :
    Fact BranchedDegreeInvariance := ⟨branchedDegreeInvariance_of_trivialBundle⟩

end MonopoleEquations
