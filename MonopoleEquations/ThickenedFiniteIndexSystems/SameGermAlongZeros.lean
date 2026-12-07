import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem
namespace DegreeElementaryProperties
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]

section
variable [Fact SameGermAlongZerosInvariance] {𝒢 𝒢' 𝒢'' : ParametrizedGaugeSystem X Y L L' G} {R R' R'' : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0}
  {t t' t'' : ℝ}

lemma hasSameGermAlongZeros_symm (hV : 𝒢.IsAdmissible) (hV' : 𝒢'.IsAdmissible) (h : 𝒢.HasSameGermAlongZeros R t 𝒢' R' t') : 𝒢'.HasSameGermAlongZeros R' t' 𝒢 R t :=
  (((Fact.out : SameGermAlongZerosInvariance) X Y L L' G 𝒢 hV R t).2.2 𝒢' R' t' hV' h).1

lemma hasSameGermAlongZeros_trans (hV : 𝒢.IsAdmissible) (hV' : 𝒢'.IsAdmissible) (h : 𝒢.HasSameGermAlongZeros R t 𝒢' R' t')
    (h' : 𝒢'.HasSameGermAlongZeros R' t' 𝒢'' R'' t'') : 𝒢.HasSameGermAlongZeros R t 𝒢'' R'' t'' :=
  (((Fact.out : SameGermAlongZerosInvariance) X Y L L' G 𝒢 hV R t).2.2 𝒢' R' t' hV' h).2.2.1 𝒢'' R'' t'' h'

lemma isRegularAt_and_signedZeroCount_eq_of_hasSameGermAlongZeros (hV : 𝒢.IsAdmissible) (hV' : 𝒢'.IsAdmissible) (h : 𝒢.HasSameGermAlongZeros R t 𝒢' R' t') (hr : 𝒢.IsRegularAt t) :
    𝒢'.IsRegularAt t' ∧ 𝒢'.signedZeroCount R' t' = 𝒢.signedZeroCount R t :=
  (((Fact.out : SameGermAlongZerosInvariance) X Y L L' G 𝒢 hV R t).2.2 𝒢' R' t' hV' h).2.2.2.1 hr

lemma isCompact_orbitZeroSetOn_of_hasSameGermAlongZeros (hV : 𝒢.IsAdmissible) (hV' : 𝒢'.IsAdmissible) (h : 𝒢.HasSameGermAlongZeros R t 𝒢' R' t')
    (hc : IsCompact (𝒢.orbitZeroSetOn {t})) : IsCompact (𝒢'.orbitZeroSetOn {t'}) :=
  (((Fact.out : SameGermAlongZerosInvariance) X Y L L' G 𝒢 hV R t).2.2 𝒢' R' t' hV' h).2.2.2.2.1 hc

end

lemma isCompact_orbitZeroSetOn_of_subset [Fact OrbitMapOpenSeparated] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hV : 𝒢.IsAdmissible) {S S' : Set ℝ}
    (h : IsCompact (𝒢.orbitZeroSetOn S')) (hS : IsClosed S) (hSS : S ⊆ S') : IsCompact (𝒢.orbitZeroSetOn S) := by
  obtain ⟨τ, hτ, hτπ⟩ := ((Fact.out : OrbitMapOpenSeparated) X Y L L' G 𝒢 hV).2.2.2.2.2
  have : 𝒢.orbitZeroSetOn S = 𝒢.orbitZeroSetOn S' ∩ τ ⁻¹' S := by
    ext q; constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, ⟨hz.1, hSS hz.2⟩, rfl⟩, by rw [mem_preimage, hτπ]; exact hz.2⟩
    · rintro ⟨⟨z, hz, rfl⟩, hq⟩
      rw [mem_preimage, hτπ] at hq
      exact ⟨z, ⟨hz.1, hq⟩, rfl⟩
  rw [this]; exact h.inter_right (hS.preimage hτ)

lemma orbitZeroSetOn_eq_empty_of_domain_empty (𝒢 : ParametrizedGaugeSystem X Y L L' G) (h : ∀ z, z ∉ 𝒢.domain) (S : Set ℝ) : 𝒢.orbitZeroSetOn S = ∅ :=
  Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem fun z hz => h z hz.1.1)

lemma signedZeroCount_eq_zero_of_orbitZeroSetOn_eq_empty (𝒢 : ParametrizedGaugeSystem X Y L L' G) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (t : ℝ)
    (h : 𝒢.orbitZeroSetOn {t} = ∅) : 𝒢.signedZeroCount R t = 0 := by
  unfold signedZeroCount; rw [h]; exact finsum_mem_empty

lemma orbitZeroSetOn_eq_empty_of_zeroSetOn_eq_empty (𝒢 : ParametrizedGaugeSystem X Y L L' G) (S : Set ℝ) (h : 𝒢.zeroSetOn S = ∅) : 𝒢.orbitZeroSetOn S = ∅ := by
  unfold orbitZeroSetOn; rw [h, image_empty]

lemma isFiniteRank_zero : IsFiniteRank (0 : X →L[ℝ] Y) := by
  unfold IsFiniteRank
  have : (0 : X →L[ℝ] Y).range = ⊥ := by
    ext y; simp
  rw [this]; infer_instance

lemma isFiniteRankLimit_zero : IsFiniteRankLimit (0 : X →L[ℝ] Y) := by
  unfold IsFiniteRankLimit; exact subset_closure isFiniteRank_zero

end DegreeElementaryProperties
end MonopoleEquations
