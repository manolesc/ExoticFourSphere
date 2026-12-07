import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.AlteredFieldOrbits
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.Rearrangement
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.ConnectingTrajectoryCriterion
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.ExistsAdaptedChart
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.IntersectionNumber

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter Metric

noncomputable section

universe u

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.RegularValuePreimage

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M]

namespace GradientSlabData

variable {S : GradientSlabData (𝓡 (n + 1)) M} {b : ℝ} {p q : M}

namespace IsolatedCriticalPair

variable (T : S.IsolatedCriticalPair p q b)
include T

omit [T2Space M] in
lemma compactSpace_levelSet : CompactSpace ↥(S.heightFunction ⁻¹' {b}) :=
  isCompact_iff_compactSpace.1 (S.isCompact_levelSet T.level_mem_Ioo)

lemma contMDiffAt_isotopy_comp_levelProjection [IsRegularValue n S.heightFunction b] (K : ℝ → ↥(S.heightFunction ⁻¹' {b}) → ↥(S.heightFunction ⁻¹' {b}))
    (hK : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 n) ∞ fun p : ↥(S.heightFunction ⁻¹' {b}) × ℝ => K p.2 p.1)
    (t : ℝ) {x : M} (hx : x ∈ S.orbitsMeetingLevel b) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) ∞
      (fun p : ℝ × M => if h : S.heightFunction (S.levelProjection b p.2) = b then ((K p.1 ⟨S.levelProjection b p.2, h⟩ : ↥(S.heightFunction ⁻¹' {b})) : M)
        else S.levelProjection b p.2) (t, x) := by
  classical
  let v₀ : ↥(S.heightFunction ⁻¹' {b}) := ⟨S.levelProjection b x, heightFunction_levelProjection hx⟩
  let πb : M → ↥(S.heightFunction ⁻¹' {b}) := fun y => if h : S.heightFunction (S.levelProjection b y) = b then ⟨S.levelProjection b y, h⟩ else v₀
  have hπ : ∀ y ∈ S.orbitsMeetingLevel b, (πb y : M) = S.levelProjection b y := fun y hy => by
    simp only [πb, heightFunction_levelProjection hy, dite_true]
  have hπs : ContMDiffAt (𝓡 (n + 1)) (𝓡 n) ∞ πb x := by
    rw [contMDiffAt_iff_comp_subtype_val (by exact le_rfl)]
    refine (T.regularInteriorLevel_level.contMDiffAt_levelProjection hx).congr_of_eventuallyEq ?_
    filter_upwards [T.regularInteriorLevel_level.isOpen_orbitsMeetingLevel.mem_nhds hx] with y hy using hπ y hy
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × M => (πb p.2, p.1)) (t, x) :=
    (hπs.comp (t, x) contMDiffAt_snd).prodMk contMDiffAt_fst
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) ∞
      (fun p : ℝ × M => ((K p.1 (πb p.2) : ↥(S.heightFunction ⁻¹' {b})) : M)) (t, x) :=
    ((RegularValuePreimage.contMDiff_levelSet_inclusion _).comp _ ((hK _).comp (t, x) h1))
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_univ.prod T.regularInteriorLevel_level.isOpen_orbitsMeetingLevel).mem_nhds ⟨mem_univ t, hx⟩] with p hp
  have hp2 : p.2 ∈ S.orbitsMeetingLevel b := hp.2
  have hF : S.heightFunction (S.levelProjection b p.2) = b := heightFunction_levelProjection hp2
  simp only [hF, dite_true, πb]

def levelIsotopyOfDiffeotopy [IsRegularValue n S.heightFunction b] (Hd : SmoothIdentityIsotopy n ↥(S.heightFunction ⁻¹' {b})) : S.LevelSetDeformation b where
  map t z := if h : S.heightFunction z = b then ((Hd.1 t) ⟨z, h⟩ : M) else z
  invMap t z := if h : S.heightFunction z = b then ((Hd.1 t).symm ⟨z, h⟩ : M) else z
  map_mem_level t z h := by simp only [h, dite_true]; exact ((Hd.1 t) ⟨z, h⟩).2
  invMap_mem_level t z h := by simp only [h, dite_true]; exact ((Hd.1 t).symm ⟨z, h⟩).2
  left_inv t z h := by
    have h' : S.heightFunction ((Hd.1 t) ⟨z, h⟩ : M) = b := ((Hd.1 t) ⟨z, h⟩).2
    simp only [h, dite_true, h', Subtype.coe_eta, Diffeomorph.symm_apply_apply]
  right_inv t z h := by
    have h' : S.heightFunction ((Hd.1 t).symm ⟨z, h⟩ : M) = b := ((Hd.1 t).symm ⟨z, h⟩).2
    simp only [h, dite_true, h', Subtype.coe_eta, Diffeomorph.apply_symm_apply]
  map_zero z h := by simp only [h, dite_true, SmoothIdentityIsotopy.apply_zero]
  contMDiffAt_map_levelProjection t x hx := T.contMDiffAt_isotopy_comp_levelProjection (fun s v => (Hd.1 s) v) Hd.contMDiff t hx
  contMDiffAt_invMap_levelProjection t x hx := T.contMDiffAt_isotopy_comp_levelProjection (fun s v => (Hd.1 s).symm v) Hd.contMDiff_symm t hx

omit T in
lemma _root_.ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.unstableSphere_eq_empty_of_le {d lam : ℕ} (h : d ≤ lam) {ε : ℝ} (hε : ε ≠ 0) :
    ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.unstableSphere (d := d) lam ε = ∅ := by
  ext y
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨hu, hs⟩
  have : ∑ i, y i ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by rw [hu i (lt_of_lt_of_le i.2 h)]; simp
  rw [this] at hs
  exact hε (pow_eq_zero_iff two_ne_zero |>.1 hs.symm)

omit T in
lemma _root_.ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.stableSphere_zero_eq_empty {d : ℕ} {ε : ℝ} (hε : ε ≠ 0) :
    ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.stableSphere (d := d) 0 ε = ∅ := by
  ext y
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨hst, hs⟩
  have : ∑ i, y i ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by rw [hst i (Nat.zero_le _)]; simp
  rw [this] at hs
  exact hε (pow_eq_zero_iff two_ne_zero |>.1 hs.symm)

lemma levelSetFlowAbove_eq_empty_of_finrank_le [SigmaCompactSpace M] {lam : ℕ} (Ψ : S.AdaptedChart p lam)
    (hlam : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) ≤ lam) : S.levelSetFlowAbove b (S.heightFunction p) = ∅ := by
  obtain ⟨R, ε, h⟩ := T.exists_isAdmissibleRadiusBelow Ψ
  rw [T.levelSetFlowAbove_eq_image_levelProjection (b₁ := S.heightFunction p + ε ^ 2) (by nlinarith [h.radius_pos]) h.value_add_sq_lt_level (h.value_add_sq_lt_level.trans T.level_lt_upper),
    T.levelSetFlowAbove_eq_image_unstableSphere Ψ h.radius_pos h.radius_lt h.closedBall_subset_target (h.value_add_sq_lt_level.trans T.level_lt_upper),
    unstableSphere_eq_empty_of_le hlam h.radius_pos.ne', image_empty, image_empty]

lemma levelSetFlowBelow_eq_empty_of_index_zero [SigmaCompactSpace M] (Ψ : S.AdaptedChart q 0) : S.levelSetFlowBelow b (S.heightFunction q) = ∅ := by
  obtain ⟨R, ε, h⟩ := T.exists_isAdmissibleRadiusAbove Ψ
  rw [T.levelSetFlowBelow_eq_image_levelProjection (b₂ := S.heightFunction q - ε ^ 2) h.level_lt_value_sub_sq (by nlinarith [h.radius_pos]),
    T.levelSetFlowBelow_eq_image_stableSphere Ψ h.radius_pos h.radius_lt h.closedBall_subset_target (T.lower_lt_level.trans h.level_lt_value_sub_sq),
    stableSphere_zero_eq_empty h.radius_pos.ne', image_empty, image_empty]

theorem exists_vectorField_noConnectingTrajectory [SigmaCompactSpace M]
    (hind : negativeIndex (secondDeriv (𝓡 (n + 1)) S.heightFunction q) ≤ negativeIndex (secondDeriv (𝓡 (n + 1)) S.heightFunction p))
    (htrans : ∀ r s : ℕ, r + s ≤ n → TransversePositionByIsotopy.{0, 0, u} r s n) :
    ∃ ξ' : (x : M) → TangentSpace (𝓡 (n + 1)) x,
      ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (fun x => (⟨x, ξ' x⟩ : TangentBundle (𝓡 (n + 1)) M)) ∧
      IsGradientAdaptedField (𝓡 (n + 1)) S.heightFunction ξ' ∧ (∀ x, S.heightFunction x ∉ Ioo (S.heightFunction p) b → ξ' x = S.vectorField x) ∧
      NoConnectingTrajectory ξ' p q ∧ NoConnectingTrajectory ξ' q p := by
  set lp := negativeIndex (secondDeriv (𝓡 (n + 1)) S.heightFunction p) with hlp
  set lq := negativeIndex (secondDeriv (𝓡 (n + 1)) S.heightFunction q) with hlq
  obtain ⟨Ψp⟩ := T.nonempty_adaptedChart_lower
  obtain ⟨Ψq⟩ := T.nonempty_adaptedChart_upper
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin
  have hlp_le : lp ≤ n + 1 := by
    have h : negativeIndex (secondDerivInChart (𝓡 (n + 1)) S.heightFunction p p) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
      negativeIndex_le_finrank _
    rw [hd] at h; exact h
  have triv : Disjoint (S.levelSetFlowAbove b (S.heightFunction p)) (S.levelSetFlowBelow b (S.heightFunction q)) → ∃ ξ' : (x : M) → TangentSpace (𝓡 (n + 1)) x,
      ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (fun x => (⟨x, ξ' x⟩ : TangentBundle (𝓡 (n + 1)) M)) ∧
      IsGradientAdaptedField (𝓡 (n + 1)) S.heightFunction ξ' ∧ (∀ x, S.heightFunction x ∉ Ioo (S.heightFunction p) b → ξ' x = S.vectorField x) ∧
      NoConnectingTrajectory ξ' p q ∧ NoConnectingTrajectory ξ' q p := fun hdisj =>
    ⟨S.vectorField, S.contMDiff_vectorField, S.isGradientLike, fun _ _ => rfl, T.noConnectingTrajectory_iff_disjoint.2 hdisj,
      IsGradientAdaptedField.noConnectingTrajectory_of_lt S.contMDiff_heightFunction S.isGradientLike (T.lower_lt_level.trans T.level_lt_upper)⟩
  by_cases hq0 : lq = 0
  · have Ψq0 : S.AdaptedChart q 0 := hq0 ▸ Ψq
    exact triv (by rw [T.levelSetFlowBelow_eq_empty_of_index_zero Ψq0]; exact disjoint_empty _)
  by_cases hpn : lp = n + 1
  · exact triv (by rw [T.levelSetFlowAbove_eq_empty_of_finrank_le Ψp (by rw [hd]; exact hpn.ge)]; exact empty_disjoint _)
  obtain ⟨l, hl⟩ : ∃ l, lq = l + 1 := Nat.exists_eq_succ_of_ne_zero hq0
  obtain ⟨m, hm⟩ : ∃ m, lp + (m + 1) = n + 1 := ⟨n - lp, by omega⟩
  have hml : m + l < n := by omega
  have hk : lp + (m + 1) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by rw [hd]; exact hm
  have hk' : (l + 1) + (n - l) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by rw [hd]; omega
  have Ψq' : S.AdaptedChart q (l + 1) := hl ▸ Ψq
  obtain ⟨R, ε, hR⟩ := T.exists_isAdmissibleRadiusBelow Ψp
  obtain ⟨R', ε', hR'⟩ := T.exists_isAdmissibleRadiusAbove Ψq'
  haveI : IsRegularValue n S.heightFunction b := T.regularInteriorLevel_level.isRegularValue
  haveI : CompactSpace ↥(S.heightFunction ⁻¹' {b}) := T.compactSpace_levelSet
  obtain ⟨Hd, hdisj⟩ := exists_diffeotopy_disjoint_range (htrans m l hml.le) hml
    (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1)
    ↥(S.heightFunction ⁻¹' {b}) (T.unstableSphere Ψp hk hR) (T.stableSphere Ψq' hk' hR')
    (T.contMDiff_unstableSphere hk hR) (T.isSmoothEmbedding_unstableSphere hk hR)
    (T.contMDiff_stableSphere hk' hR') (T.isSmoothEmbedding_stableSphere hk' hR')
  let A : S.GradientAlterationData p q b :=
    { toIsolatedCriticalPair := T, cutLevel := (S.heightFunction p + b) / 2, margin := (b - S.heightFunction p) / 8,
      lower_lt_cutLevel := by linarith [T.lower_lt_level], margin_pos := by linarith [T.lower_lt_level], add_margin_lt_sub_margin := by linarith [T.lower_lt_level],
      levelIsotopy := T.levelIsotopyOfDiffeotopy Hd }
  refine ⟨A.alteredField, A.contMDiff_alteredField, A.isGradientLike_alteredField, fun x hx => A.alteredField_eq_of_not_mem ?_, ?_, ?_⟩
  · intro h
    have h1 : (S.heightFunction p + b) / 2 + (b - S.heightFunction p) / 8 ≤ S.heightFunction x := h.1
    have h2 : S.heightFunction x ≤ b - (b - S.heightFunction p) / 8 := h.2
    exact hx ⟨by linarith [T.lower_lt_level], by linarith [T.lower_lt_level]⟩
  · refine (A.isolatedCriticalPair_alteredGradientSlabData.noConnectingTrajectory_iff_disjoint).2 ?_
    show Disjoint (A.alteredGradientSlabData.levelSetFlowAbove b (S.heightFunction p)) (A.alteredGradientSlabData.levelSetFlowBelow b (S.heightFunction q))
    rw [A.levelSetFlowAbove_alteredGradientSlabData, A.levelSetFlowBelow_alteredGradientSlabData, ← T.image_coe_range_unstableSphere hk hR, ← T.image_coe_range_stableSphere hk' hR']
    have hG : A.levelIsotopy.map 1 '' (Subtype.val '' range (T.unstableSphere Ψp hk hR)) =
        Subtype.val '' range (Hd.1 1 ∘ T.unstableSphere Ψp hk hR) := by
      rw [range_comp, image_image, image_image]
      refine image_congr' fun v => ?_
      show (if h : S.heightFunction (v : M) = b then ((Hd.1 1) ⟨v, h⟩ : M) else v) = ((Hd.1 1) v : M)
      have hv : S.heightFunction (v : M) = b := v.2
      rw [dif_pos hv]
    rw [hG]
    exact (Set.disjoint_image_iff Subtype.val_injective).2 hdisj
  · exact IsGradientAdaptedField.noConnectingTrajectory_of_lt S.contMDiff_heightFunction A.isGradientLike_alteredField (T.lower_lt_level.trans T.level_lt_upper)

end IsolatedCriticalPair

end GradientSlabData

theorem exists_vectorField_noConnectingTrajectory [SigmaCompactSpace M] {F : M → ℝ}
    {ξ : (x : M) → TangentSpace (𝓡 (n + 1)) x}
    (hF : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ F)
    (hξ : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (fun x => (⟨x, ξ x⟩ : TangentBundle (𝓡 (n + 1)) M)))
    (hgl : IsGradientAdaptedField (𝓡 (n + 1)) F ξ) {a₀ b₀ : ℝ} (hK : IsCompact (F ⁻¹' Icc a₀ b₀))
    {p q : M} (hp : IsCriticalPoint (𝓡 (n + 1)) F p) (hq : IsCriticalPoint (𝓡 (n + 1)) F q)
    (hpv : F p ∈ Ioo a₀ b₀) (hqv : F q ∈ Ioo a₀ b₀) (hlt : F p < F q)
    (honly : ∀ z, IsCriticalPoint (𝓡 (n + 1)) F z → F z ∈ Ioo a₀ b₀ → z = p ∨ z = q)
    (hind : negativeIndex (secondDeriv (𝓡 (n + 1)) F q) ≤ negativeIndex (secondDeriv (𝓡 (n + 1)) F p))
    (htrans : ∀ r s : ℕ, r + s ≤ n → TransversePositionByIsotopy.{0, 0, u} r s n) :
    ∃ ξ' : (x : M) → TangentSpace (𝓡 (n + 1)) x,
      ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (fun x => (⟨x, ξ' x⟩ : TangentBundle (𝓡 (n + 1)) M)) ∧
      IsGradientAdaptedField (𝓡 (n + 1)) F ξ' ∧ (∀ x, F x ∉ Ioo (F p) (F q) → ξ' x = ξ x) ∧
      NoConnectingTrajectory ξ' p q ∧ NoConnectingTrajectory ξ' q p := by
  set δ := min (F p - a₀) (b₀ - F q) / 3 with hδ
  have hδpos : 0 < δ := by rw [hδ]; exact div_pos (lt_min (by linarith [hpv.1]) (by linarith [hqv.2])) (by norm_num)
  have hδ₁ : a₀ + 2 * δ < F p := by
    have : δ ≤ (F p - a₀) / 3 := by rw [hδ]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have hδ₂ : F q < b₀ - 2 * δ := by
    have : δ ≤ (b₀ - F q) / 3 := by rw [hδ]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  let S : GradientSlabData (𝓡 (n + 1)) M :=
    { heightFunction := F, vectorField := ξ, lower := a₀, upper := b₀, margin := δ, contMDiff_heightFunction := hF, contMDiff_vectorField := hξ,
      isGradientLike := hgl, margin_pos := hδpos, lower_add_two_mul_margin_lt_upper_sub := by linarith, isCompact_preimage_Icc := hK }
  have T : S.IsolatedCriticalPair p q ((F p + F q) / 2) :=
    { isCriticalPoint_lower := hp, isCriticalPoint_upper := hq, lower_mem_innerWindow := ⟨hδ₁, by show F p < b₀ - 2 * δ; linarith⟩,
      upper_mem_innerWindow := ⟨by show a₀ + 2 * δ < F q; linarith, hδ₂⟩,
      lower_lt_level := by show F p < _; linarith, level_lt_upper := by show _ < F q; linarith,
      eq_or_eq_of_isCriticalPoint := fun z hz hw => honly z hz ⟨by linarith [hw.1], by linarith [hw.2]⟩ }
  obtain ⟨ξ', h1, h2, h3, h4, h5⟩ := T.exists_vectorField_noConnectingTrajectory hind htrans
  refine ⟨ξ', h1, h2, fun x hx => h3 x fun h => hx ⟨h.1, ?_⟩, h4, h5⟩
  show F x < F q
  have : F x < (F p + F q) / 2 := h.2
  linarith

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
