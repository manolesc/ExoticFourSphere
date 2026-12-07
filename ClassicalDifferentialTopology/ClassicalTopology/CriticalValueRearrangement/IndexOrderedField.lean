import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.SlabIsotopy
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.DisjointUnionSpheres
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.ExistsSphereRadii
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.ConnectingTrajectoryLevelCrossing
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.IndexZeroNoConnectingTrajectory

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter Metric

noncomputable section

universe u

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.RegularValuePreimage

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M]

namespace GradientSlabData

variable {S : GradientSlabData (𝓡 (n + 1)) M} {b : ℝ}

namespace RegularInteriorLevel

variable (hb : S.RegularInteriorLevel b)
include hb

omit [T2Space M] in
lemma compactSpace_levelSet : CompactSpace ↥(S.heightFunction ⁻¹' {b}) :=
  isCompact_iff_compactSpace.1 (S.isCompact_levelSet hb.level_mem_Ioo)

lemma contMDiffAt_comp_levelProjection [IsRegularValue n S.heightFunction b] (K : ℝ → ↥(S.heightFunction ⁻¹' {b}) → ↥(S.heightFunction ⁻¹' {b}))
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
    refine (hb.contMDiffAt_levelProjection hx).congr_of_eventuallyEq ?_
    filter_upwards [hb.isOpen_orbitsMeetingLevel.mem_nhds hx] with y hy using hπ y hy
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × M => (πb p.2, p.1)) (t, x) :=
    (hπs.comp (t, x) contMDiffAt_snd).prodMk contMDiffAt_fst
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) ∞
      (fun p : ℝ × M => ((K p.1 (πb p.2) : ↥(S.heightFunction ⁻¹' {b})) : M)) (t, x) :=
    ((RegularValuePreimage.contMDiff_levelSet_inclusion _).comp _ ((hK _).comp (t, x) h1))
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_univ.prod hb.isOpen_orbitsMeetingLevel).mem_nhds ⟨mem_univ t, hx⟩] with p hp
  have hp2 : p.2 ∈ S.orbitsMeetingLevel b := hp.2
  have hF : S.heightFunction (S.levelProjection b p.2) = b := heightFunction_levelProjection hp2
  simp only [hF, dite_true, πb]

def levelIsotopyOfDiffeotopy [IsRegularValue n S.heightFunction b] (Hd : SmoothIdentityIsotopy n ↥(S.heightFunction ⁻¹' {b})) : S.LevelSetDeformation b where
  map t z := if h : S.heightFunction z = b then ((Hd.toFun t) ⟨z, h⟩ : M) else z
  invMap t z := if h : S.heightFunction z = b then ((Hd.toFun t).symm ⟨z, h⟩ : M) else z
  map_mem_level t z h := by simp only [h, dite_true]; exact ((Hd.toFun t) ⟨z, h⟩).2
  invMap_mem_level t z h := by simp only [h, dite_true]; exact ((Hd.toFun t).symm ⟨z, h⟩).2
  left_inv t z h := by
    have h' : S.heightFunction ((Hd.toFun t) ⟨z, h⟩ : M) = b := ((Hd.toFun t) ⟨z, h⟩).2
    simp only [h, dite_true, h', Subtype.coe_eta, Diffeomorph.symm_apply_apply]
  right_inv t z h := by
    have h' : S.heightFunction ((Hd.toFun t).symm ⟨z, h⟩ : M) = b := ((Hd.toFun t).symm ⟨z, h⟩).2
    simp only [h, dite_true, h', Subtype.coe_eta, Diffeomorph.apply_symm_apply]
  map_zero z h := by simp only [h, dite_true, SmoothIdentityIsotopy.apply_zero]
  contMDiffAt_map_levelProjection t x hx := hb.contMDiffAt_comp_levelProjection (fun s v => (Hd.toFun s) v) Hd.contMDiff t hx
  contMDiffAt_invMap_levelProjection t x hx := hb.contMDiffAt_comp_levelProjection (fun s v => (Hd.toFun s).symm v) Hd.contMDiff_symm t hx

lemma levelIsotopyOfDiffeotopy_map [IsRegularValue n S.heightFunction b] (Hd : SmoothIdentityIsotopy n ↥(S.heightFunction ⁻¹' {b})) (t : ℝ) {z : M}
    (hz : S.heightFunction z = b) : (hb.levelIsotopyOfDiffeotopy Hd).map t z = ((Hd.toFun t) ⟨z, hz⟩ : M) := by
  simp only [levelIsotopyOfDiffeotopy, hz, dite_true]

end RegularInteriorLevel

theorem exists_field_noConnectingTrajectory_family [SigmaCompactSpace M]
    (htrans : ∀ r s : ℕ, r + s ≤ n → TransversePositionByIsotopy.{0, 0, u} r s n)
    {lo hi : ℝ} (hlo : S.lower + 2 * S.margin ≤ lo) (hhi : hi ≤ S.upper - 2 * S.margin) (hb : b ∈ Ioo lo hi)
    (hreg : ∀ c ∈ Ioo lo hi, S.RegularInteriorLevel c)
    {y : M} (Ay : S.CriticalPointAboveLevel y b) {l m : ℕ} (hly : negativeIndex (secondDeriv (𝓡 (n + 1)) S.heightFunction y) = l + 1) (hml : m + l < n)
    {k : ℕ} (x : Fin (k + 1) → M) (Cx : ∀ i, S.CriticalPointBelowLevel (x i) b)
    (hmx : ∀ i, negativeIndex (secondDeriv (𝓡 (n + 1)) S.heightFunction (x i)) + (m + 1) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (hxinj : Injective x) :
    ∃ ξ' : (z : M) → TangentSpace (𝓡 (n + 1)) z,
      ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (fun z => (⟨z, ξ' z⟩ : TangentBundle (𝓡 (n + 1)) M)) ∧
      IsGradientAdaptedField (𝓡 (n + 1)) S.heightFunction ξ' ∧ (∀ z, S.heightFunction z ∉ Ioo lo b → ξ' z = S.vectorField z) ∧
      ∀ i, NoConnectingTrajectory ξ' (x i) y := by
  have hbreg : S.RegularInteriorLevel b := hreg b hb
  haveI := hbreg.isRegularValue
  haveI := hbreg.compactSpace_levelSet
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin
  have hΨ : ∀ i, Nonempty (S.AdaptedChart (x i) (negativeIndex (secondDeriv (𝓡 (n + 1)) S.heightFunction (x i)))) := fun i =>
    S.nonempty_adaptedChart_of_isCriticalPoint (Cx i).isCriticalPoint (Cx i).value_mem_Ioo
  have Ψ : ∀ i, S.AdaptedChart (x i) (negativeIndex (secondDeriv (𝓡 (n + 1)) S.heightFunction (x i))) := fun i => (hΨ i).some
  have hRε : ∀ i, ∃ R ε, (Ψ i).UnstableSphereRadii b R ε := fun i => (Cx i).exists_unstableSphereRadii (Ψ i)
  choose R ε hR using hRε
  obtain ⟨Ψy⟩ := S.nonempty_adaptedChart_of_isCriticalPoint Ay.isCriticalPoint Ay.value_mem_Ioo
  rw [hly] at Ψy
  obtain ⟨Ry, εy, hy⟩ := Ay.exists_stableSphereRadii Ψy
  have hk' : (l + 1) + (n - l) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by rw [hd]; omega
  set φ : Fin (k + 1) → UnitSphere m → ↥(S.heightFunction ⁻¹' {b}) := fun i => (Cx i).unstableSphere (Ψ i) (hmx i) (hR i) with hφ
  set ψ : UnitSphere l → ↥(S.heightFunction ⁻¹' {b}) := Ay.stableSphere Ψy hk' hy with hψ
  have hdis : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)) := fun i j hij => by
    change Disjoint (range ((Cx i).unstableSphere (Ψ i) (hmx i) (hR i))) (range ((Cx j).unstableSphere (Ψ j) (hmx j) (hR j)))
    rw [(Cx i).range_unstableSphere (hmx i) (hR i), (Cx j).range_unstableSphere (hmx j) (hR j)]
    exact (disjoint_unstableSetInLevel (hxinj.ne hij) b).preimage _
  obtain ⟨Hd, hH⟩ := exists_diffeotopy_disjoint_family (htrans m l hml.le) hml φ
    (fun i => (Cx i).contMDiff_unstableSphere (hmx i) (hR i)) (fun i => (Cx i).mfderiv_unstableSphere_injective (hmx i) (hR i))
    (fun i => (Cx i).unstableSphere_injective (hmx i) (hR i)) hdis ψ (Ay.contMDiff_stableSphere hk' hy)
    (Ay.isSmoothEmbedding_stableSphere hk' hy)
  set a := (lo + b) / 2 with ha
  set ε₀ := (b - a) / 4 with hε₀
  have hab : lo < a ∧ a < b := ⟨by rw [ha]; linarith [hb.1], by rw [ha]; linarith [hb.1]⟩
  let A : S.SlabIsotopyData b :=
    { slabLower := a, cutoffMargin := ε₀, regularLower := lo, regularUpper := hi, lower_add_two_mul_margin_le_regularLower := hlo, regularUpper_le_upper_sub_two_mul_margin := hhi, regularLower_lt_slabLower := hab.1, lt_regularUpper := hb.2,
      cutoffMargin_pos := by rw [hε₀]; linarith [hab.2], slabLower_add_cutoffMargin_lt_sub_cutoffMargin := by rw [hε₀]; linarith [hab.2], regularInteriorLevel_of_mem_Ioo := hreg,
      levelIsotopy := hbreg.levelIsotopyOfDiffeotopy Hd }
  refine ⟨A.alteredVectorField, A.contMDiff_alteredVectorField, A.isGradientLike_alteredVectorField, fun z hz => A.alteredVectorField_eq_of_not_mem fun h => hz
    ⟨hab.1.trans (lt_of_lt_of_le (by linarith [A.cutoffMargin_pos]) h.1), lt_of_le_of_lt h.2 (by linarith [A.cutoffMargin_pos])⟩, fun i => ?_⟩
  rintro ⟨γ, hγ, hγx, hγy⟩
  have hxm : S.heightFunction (x i) ∈ Icc (S.lower + 2 * S.margin) (S.upper - 2 * S.margin) := Ioo_subset_Icc_self (Cx i).value_mem_Ioo
  have hym : S.heightFunction y ∈ Icc (S.lower + 2 * S.margin) (S.upper - 2 * S.margin) := Ioo_subset_Icc_self Ay.value_mem_Ioo
  obtain ⟨t₀, hz, -⟩ := A.alteredData.exists_mem_unstableSetInLevel_inter_stableSetInLevel (p := x i) (q := y) (b := b) hxm hym (Cx i).value_lt_level Ay.level_lt_value hγ hγx hγy
  rw [A.unstableSetInLevel_alteredData, A.stableSetInLevel_alteredData] at hz
  obtain ⟨⟨w, hw, hwz⟩, hzW⟩ := hz
  have hwb : S.heightFunction w = b := hw.1
  have hwφ : (⟨w, hwb⟩ : ↥(S.heightFunction ⁻¹' {b})) ∈ range (φ i) := by
    rw [hφ, (Cx i).range_unstableSphere (hmx i) (hR i)]; exact hw
  obtain ⟨u, hu⟩ := hwφ
  have hzb : S.heightFunction (γ t₀) = b := hzW.1
  have hzψ : (⟨γ t₀, hzb⟩ : ↥(S.heightFunction ⁻¹' {b})) ∈ range ψ := by
    rw [hψ, Ay.range_stableSphere hk' hy]; exact hzW
  have hG : (Hd.toFun 1) (φ i u) = ⟨γ t₀, hzb⟩ := by
    apply Subtype.ext
    show ((Hd.toFun 1) (φ i u) : M) = γ t₀
    rw [hu, ← hwz]
    exact (hbreg.levelIsotopyOfDiffeotopy_map Hd 1 hwb).symm
  exact Set.disjoint_left.1 (hH i) ⟨u, rfl⟩ (show (Hd.toFun 1 ∘ φ i) u ∈ range ψ by rw [comp_apply, hG]; exact hzψ)

end GradientSlabData

section

variable {S : GradientSlabData (𝓡 (n + 1)) M}

omit [T2Space M] in
lemma normalFormQuadratic_nonpos_of_le {d lam : ℕ} (hlam : d ≤ lam) (y : Fin d → ℝ) : normalFormQuadratic lam y ≤ 0 := by
  unfold normalFormQuadratic
  refine Finset.sum_nonpos fun i _ => ?_
  have : normalFormSign lam i = -1 := by unfold normalFormSign; rw [if_pos (lt_of_lt_of_le i.2 hlam)]
  rw [this]; nlinarith [sq_nonneg (y i)]

theorem IsGradientAdaptedField.noConnectingTrajectory_of_finrank_le_negativeIndex {F : M → ℝ} {ξ : (x : M) → TangentSpace (𝓡 (n + 1)) x}
    (hF : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ F)
    (hξ : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent 1 (fun x => (⟨x, ξ x⟩ : TangentBundle (𝓡 (n + 1)) M)))
    (hgl : IsGradientAdaptedField (𝓡 (n + 1)) F ξ) {c y : M} (hc : IsCriticalPoint (𝓡 (n + 1)) F c)
    (htop : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) ≤ negativeIndex (secondDeriv (𝓡 (n + 1)) F c)) (hyc : y ≠ c) :
    NoConnectingTrajectory ξ c y := by
  rintro ⟨γ, hγ, hcv, hy⟩
  have hderiv : ∀ s, HasDerivAt (F ∘ γ) (tangentDeriv (𝓡 (n + 1)) F (γ s) (ξ (γ s))) s := fun s =>
    hγ.hasDerivAt_comp s (hF.mdifferentiableAt (by simp))
  have hmono : Monotone (F ∘ γ) :=
    monotone_of_deriv_nonneg (fun s => (hderiv s).differentiableAt) fun s => by
      rw [(hderiv s).deriv]; exact hgl.directionalDeriv_nonneg _
  have hge : ∀ s, F c ≤ F (γ s) := fun s => hmono.le_of_tendsto ((hF.continuous.tendsto c).comp hcv) s
  obtain ⟨Ψ, -⟩ := hgl.exists_normalFormChart c hc
  obtain ⟨t₀, ht₀⟩ := (hcv.eventually (Ψ.chart.open_source.mem_nhds Ψ.mem_source)).exists_forall_of_atBot
  have hle : ∀ s, s ≤ t₀ → F (γ s) ≤ F c := fun s hs => by
    rw [Ψ.eq_add_normalFormQuadratic _ (ht₀ s hs)]
    linarith [normalFormQuadratic_nonpos_of_le htop (Ψ.chart (γ s))]
  set s₀ := t₀ - 1 with hs₀
  have hconst : (F ∘ γ) =ᶠ[𝓝 s₀] fun _ => F c :=
    eventuallyEq_of_mem (Iio_mem_nhds (show s₀ < t₀ by rw [hs₀]; linarith)) fun r hr =>
      le_antisymm (hle r (le_of_lt hr)) (hge r)
  have hD : tangentDeriv (𝓡 (n + 1)) F (γ s₀) (ξ (γ s₀)) = 0 :=
    (hderiv s₀).unique (hconst.hasDerivAt_iff.2 (hasDerivAt_const s₀ _))
  have hcrit : IsCriticalPoint (𝓡 (n + 1)) F (γ s₀) := (hgl.directionalDeriv_eq_zero_iff _).1 hD
  have hcurve : IsMIntegralCurve (fun _ : ℝ => γ s₀) ξ := by
    intro s
    have h := hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 (n + 1)) (γ s₀) s
    rwa [hgl.eq_zero_of_isCriticalPoint hcrit, ContinuousLinearMap.smulRight_zero]
  have hγeq : γ = fun _ => γ s₀ := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := s₀) hξ hγ hcurve rfl
  rw [hγeq] at hcv hy
  exact hyc ((tendsto_nhds_unique tendsto_const_nhds hy).symm.trans (tendsto_nhds_unique tendsto_const_nhds hcv))

omit [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M] in
lemma le_of_isMIntegralCurve_tendsto_atTop {F : M → ℝ} {ξ : (x : M) → TangentSpace (𝓡 (n + 1)) x}
    (hF : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ F) (hgl : IsGradientAdaptedField (𝓡 (n + 1)) F ξ) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ ξ) {y : M} (hy : Tendsto γ atTop (𝓝 y)) (s : ℝ) : F (γ s) ≤ F y := by
  have hderiv : ∀ s, HasDerivAt (F ∘ γ) (tangentDeriv (𝓡 (n + 1)) F (γ s) (ξ (γ s))) s := fun s =>
    hγ.hasDerivAt_comp s (hF.mdifferentiableAt (by simp))
  have hmono : Monotone (F ∘ γ) :=
    monotone_of_deriv_nonneg (fun s => (hderiv s).differentiableAt) fun s => by
      rw [(hderiv s).deriv]; exact hgl.directionalDeriv_nonneg _
  exact hmono.ge_of_tendsto ((hF.continuous.tendsto y).comp hy) s

omit [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M] in
lemma NoConnectingTrajectory.of_eq_of_le {F : M → ℝ} {ξ₁ ξ₂ : (x : M) → TangentSpace (𝓡 (n + 1)) x}
    (hF : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ F) (hgl₂ : IsGradientAdaptedField (𝓡 (n + 1)) F ξ₂) {c : ℝ}
    (heq : ∀ z, F z ≤ c → ξ₂ z = ξ₁ z) {x y : M} (hyc : F y ≤ c) (h : NoConnectingTrajectory ξ₁ x y) :
    NoConnectingTrajectory ξ₂ x y := by
  rintro ⟨γ, hγ, hx, hy⟩
  refine h ⟨γ, fun s => ?_, hx, hy⟩
  have := hγ s
  rwa [heq _ ((le_of_isMIntegralCurve_tendsto_atTop hF hgl₂ hγ hy s).trans hyc)] at this

end

namespace GradientSlabData

variable (S : GradientSlabData (𝓡 (n + 1)) M)

abbrev withGradientLikeField (ξ' : (x : M) → TangentSpace (𝓡 (n + 1)) x)
    (hξ' : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (fun x => (⟨x, ξ' x⟩ : TangentBundle (𝓡 (n + 1)) M)))
    (hgl : IsGradientAdaptedField (𝓡 (n + 1)) S.heightFunction ξ') : GradientSlabData (𝓡 (n + 1)) M :=
  { S with vectorField := ξ', contMDiff_vectorField := hξ', isGradientLike := hgl }

variable {S}

theorem exists_field_noConnectingTrajectory_same_index [SigmaCompactSpace M] (htrans : ∀ r s : ℕ, r + s ≤ n → TransversePositionByIsotopy.{0, 0, u} r s n)
    (hwin : ∀ c, IsCriticalPoint (𝓡 (n + 1)) S.heightFunction c → S.heightFunction c ∈ Ioo (S.lower + 2 * S.margin) (S.upper - 2 * S.margin))
    (hinj : ∀ c c', IsCriticalPoint (𝓡 (n + 1)) S.heightFunction c → IsCriticalPoint (𝓡 (n + 1)) S.heightFunction c' → S.heightFunction c = S.heightFunction c' → c = c')
    (hord : ∀ c c', IsCriticalPoint (𝓡 (n + 1)) S.heightFunction c → IsCriticalPoint (𝓡 (n + 1)) S.heightFunction c' →
      negativeIndex (secondDeriv (𝓡 (n + 1)) S.heightFunction c) < negativeIndex (secondDeriv (𝓡 (n + 1)) S.heightFunction c') → S.heightFunction c < S.heightFunction c') :
    ∃ ξ' : (x : M) → TangentSpace (𝓡 (n + 1)) x,
      ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (fun x => (⟨x, ξ' x⟩ : TangentBundle (𝓡 (n + 1)) M)) ∧
      IsGradientAdaptedField (𝓡 (n + 1)) S.heightFunction ξ' ∧
      (∀ z, S.heightFunction z ∉ Ioo (S.lower + 2 * S.margin) (S.upper - 2 * S.margin) → ξ' z = S.vectorField z) ∧
      ∀ c c', IsCriticalPoint (𝓡 (n + 1)) S.heightFunction c → IsCriticalPoint (𝓡 (n + 1)) S.heightFunction c' →
        negativeIndex (secondDeriv (𝓡 (n + 1)) S.heightFunction c) = negativeIndex (secondDeriv (𝓡 (n + 1)) S.heightFunction c') → c ≠ c' → NoConnectingTrajectory ξ' c c' := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin
  set K : Set M := {c | IsCriticalPoint (𝓡 (n + 1)) S.heightFunction c} with hK
  have hKfin : K.Finite := S.finite_criticalPoints_slab.subset fun c hc => ⟨hc, by
    have := hwin c hc; exact ⟨by linarith [this.1, S.margin_pos], by linarith [this.2, S.margin_pos]⟩⟩
  let ind : M → ℕ := fun c => negativeIndex (secondDeriv (𝓡 (n + 1)) S.heightFunction c)
  have claim : ∀ (k : ℕ) (t : ℝ), (K ∩ {c | S.heightFunction c ≤ t}).ncard ≤ k →
      ∃ ξ' : (x : M) → TangentSpace (𝓡 (n + 1)) x,
        ∃ hξ' : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (fun x => (⟨x, ξ' x⟩ : TangentBundle (𝓡 (n + 1)) M)),
        ∃ hgl : IsGradientAdaptedField (𝓡 (n + 1)) S.heightFunction ξ',
        (∀ z, S.heightFunction z ∉ Ioo (S.lower + 2 * S.margin) (S.upper - 2 * S.margin) → ξ' z = S.vectorField z) ∧
        ∀ c c', IsCriticalPoint (𝓡 (n + 1)) S.heightFunction c → IsCriticalPoint (𝓡 (n + 1)) S.heightFunction c' → S.heightFunction c' ≤ t →
          ind c = ind c' → c ≠ c' → NoConnectingTrajectory ξ' c c' := by
    intro k
    induction k with
    | zero =>
      intro t ht
      refine ⟨S.vectorField, S.contMDiff_vectorField, S.isGradientLike, fun _ _ => rfl, fun c c' hc hc' hle _ _ => ?_⟩
      have h0 : (K ∩ {c | S.heightFunction c ≤ t}).ncard = 0 := Nat.le_zero.1 ht
      rw [Set.ncard_eq_zero (hKfin.subset inter_subset_left)] at h0
      exact absurd (show c' ∈ K ∩ {c | S.heightFunction c ≤ t} from ⟨hc', hle⟩) (by rw [h0]; exact notMem_empty _)
    | succ k ih =>
      intro t ht
      by_cases hne : (K ∩ {c | S.heightFunction c ≤ t}).Nonempty
      swap
      · rw [not_nonempty_iff_eq_empty] at hne
        refine ⟨S.vectorField, S.contMDiff_vectorField, S.isGradientLike, fun _ _ => rfl, fun c c' hc hc' hle _ _ => ?_⟩
        exact absurd (show c' ∈ K ∩ {c | S.heightFunction c ≤ t} from ⟨hc', hle⟩) (by rw [hne]; exact notMem_empty _)
      obtain ⟨y, ⟨hyK, hyt⟩, hymax⟩ := Set.exists_max_image _ S.heightFunction (hKfin.subset inter_subset_left) hne
      have hyw := hwin y hyK
      obtain ⟨ρ₀, hρ₀, hgap₀⟩ := exists_criticalValue_gap_below (S.finite_criticalPoints_innerWindow S.finite_criticalPoints_slab)
        (q := y) ⟨by linarith [hyw.1, S.margin_pos], by linarith [hyw.2, S.margin_pos]⟩
      set ρ := min ρ₀ ((S.heightFunction y - (S.lower + 2 * S.margin)) / 2) with hρ
      have hρpos : 0 < ρ := lt_min hρ₀ (by linarith [hyw.1])
      have hρle : ρ ≤ ρ₀ := min_le_left _ _
      have hgap : ∀ c, IsCriticalPoint (𝓡 (n + 1)) S.heightFunction c → S.heightFunction c ∉ Ico (S.heightFunction y - ρ) (S.heightFunction y) := fun c hc h =>
        hgap₀ c hc ⟨by linarith [h.1], h.2⟩
      set lo := S.heightFunction y - ρ with hlo_def
      have hlo : S.lower + 2 * S.margin ≤ lo := by
        have : ρ ≤ (S.heightFunction y - (S.lower + 2 * S.margin)) / 2 := min_le_right _ _
        rw [hlo_def]; linarith
      have hlo_lt : lo < S.heightFunction y := by rw [hlo_def]; linarith
      have hsub : K ∩ {c | S.heightFunction c ≤ lo} ⊆ (K ∩ {c | S.heightFunction c ≤ t}) \ {y} := by
        rintro c ⟨hcK, hcle⟩
        refine ⟨⟨hcK, hcle.trans (hlo_lt.le.trans hyt)⟩, fun hcy => ?_⟩
        rw [mem_singleton_iff] at hcy; subst hcy; exact absurd hcle (not_le.2 hlo_lt)
      have hcard : (K ∩ {c | S.heightFunction c ≤ lo}).ncard ≤ k := by
        have h1 := Set.ncard_le_ncard hsub ((hKfin.subset inter_subset_left).diff)
        have h2 := Set.ncard_diff_singleton_add_one (show y ∈ K ∩ {c | S.heightFunction c ≤ t} from ⟨hyK, hyt⟩)
          (hKfin.subset inter_subset_left)
        omega
      obtain ⟨ξ₁, hξ₁, hgl₁, heq₁, hno₁⟩ := ih lo hcard
      have hbelow : ∀ c, IsCriticalPoint (𝓡 (n + 1)) S.heightFunction c → S.heightFunction c < S.heightFunction y → S.heightFunction c ≤ lo := fun c hc hlt => by
        by_contra h; push Not at h; exact hgap c hc ⟨h.le, hlt⟩
      have hlt_of : ∀ c, IsCriticalPoint (𝓡 (n + 1)) S.heightFunction c → S.heightFunction c ≤ t → c ≠ y → S.heightFunction c < S.heightFunction y := fun c hc hct hcy =>
        lt_of_le_of_ne (hymax c ⟨hc, hct⟩) fun h => hcy (hinj c y hc hyK h)
      set S₁ : GradientSlabData (𝓡 (n + 1)) M := S.withGradientLikeField ξ₁ hξ₁ hgl₁ with hS₁
      suffices step : ∃ ξ₂ : (x : M) → TangentSpace (𝓡 (n + 1)) x,
          ∃ hξ₂ : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (fun x => (⟨x, ξ₂ x⟩ : TangentBundle (𝓡 (n + 1)) M)),
          ∃ hgl₂ : IsGradientAdaptedField (𝓡 (n + 1)) S.heightFunction ξ₂,
          (∀ z, S.heightFunction z ∉ Ioo lo (S.heightFunction y) → ξ₂ z = ξ₁ z) ∧
          ∀ c, IsCriticalPoint (𝓡 (n + 1)) S.heightFunction c → ind c = ind y → c ≠ y → NoConnectingTrajectory ξ₂ c y by
        obtain ⟨ξ₂, hξ₂, hgl₂, heq₂, hno₂⟩ := step
        refine ⟨ξ₂, hξ₂, hgl₂, fun z hz => ?_, fun c c' hc hc' hle hidx hcc' => ?_⟩
        · rw [heq₂ z fun h => hz ⟨lt_of_le_of_lt hlo h.1, h.2.trans hyw.2⟩, heq₁ z hz]
        · by_cases hc'y : c' = y
          · subst hc'y; exact hno₂ c hc hidx hcc'
          · have h1 : S.heightFunction c' ≤ lo := hbelow c' hc' (hlt_of c' hc' hle hc'y)
            exact NoConnectingTrajectory.of_eq_of_le S.contMDiff_heightFunction hgl₂ (fun z hz => heq₂ z fun h => not_lt.2 hz h.1) h1
              (hno₁ c c' hc hc' h1 hidx hcc')
      set lam := ind y with hlam_def
      set srcs : Set M := K ∩ {c | ind c = lam ∧ S.heightFunction c < S.heightFunction y} with hsrcs
      have hsfin : srcs.Finite := hKfin.subset inter_subset_left
      by_cases htriv : lam = 0 ∨ n + 1 ≤ lam ∨ srcs = ∅
      · refine ⟨ξ₁, hξ₁, hgl₁, fun _ _ => rfl, fun c hc hidx hcy => ?_⟩
        rcases lt_or_gt_of_ne (fun h => hcy (hinj c y hc hyK h)) with hlt | hgt
        · rcases htriv with h0 | htop | hempty
          · exact IsGradientAdaptedField.noConnectingTrajectory_of_negativeIndex_eq_zero S.contMDiff_heightFunction (hξ₁.of_le (by norm_cast)) hgl₁ hyK
              (by show ind y = 0; rw [← hlam_def]; exact h0) hcy
          · exact IsGradientAdaptedField.noConnectingTrajectory_of_finrank_le_negativeIndex S.contMDiff_heightFunction (hξ₁.of_le (by norm_cast)) hgl₁ hc
              (by rw [hd]; show n + 1 ≤ ind c; rw [hidx]; exact htop) (Ne.symm hcy)
          · exact absurd (show c ∈ srcs from ⟨hc, hidx, hlt⟩) (by rw [hempty]; exact notMem_empty _)
        · exact IsGradientAdaptedField.noConnectingTrajectory_of_lt S.contMDiff_heightFunction hgl₁ hgt
      push Not at htriv
      obtain ⟨hlam0, hlamtop, hsne⟩ := htriv
      obtain ⟨l, hl⟩ : ∃ l, lam = l + 1 := Nat.exists_eq_add_one_of_ne_zero hlam0
      obtain ⟨m, hm⟩ : ∃ m, lam + (m + 1) = n + 1 := ⟨n - lam, by omega⟩
      have hml : m + l < n := by omega
      obtain ⟨k', ek⟩ : ∃ k', Nonempty (srcs ≃ Fin (k' + 1)) := by
        haveI := hsfin.fintype
        have hpos : 0 < Fintype.card srcs := Fintype.card_pos_iff.2 hsne.to_subtype
        exact ⟨Fintype.card srcs - 1, ⟨(Fintype.equivFin srcs).trans (finCongr (by omega))⟩⟩
      obtain ⟨e⟩ := ek
      set x : Fin (k' + 1) → M := fun i => (e.symm i : M) with hx
      have hxmem : ∀ i, x i ∈ srcs := fun i => (e.symm i).2
      have hxinj : Injective x := fun i j h => e.symm.injective (Subtype.ext h)
      set b := S.heightFunction y - ρ / 2 with hb_def
      have hbI : b ∈ Ioo lo (S.heightFunction y) := ⟨by rw [hb_def, hlo_def]; linarith, by rw [hb_def]; linarith⟩
      have hreg : ∀ c ∈ Ioo lo (S.heightFunction y), S₁.RegularInteriorLevel c := fun c hc =>
        ⟨⟨by show S.lower + S.margin < c; linarith [hc.1, S.margin_pos], by show c < S.upper - S.margin; linarith [hc.2, hyw.2, S.margin_pos]⟩,
          fun z hz hzc => by
            have hz' : S.heightFunction z = c := hz
            exact hgap z hzc ⟨by show S.heightFunction y - ρ ≤ S.heightFunction z; rw [hz']; exact hc.1.le, by rw [hz']; exact hc.2⟩⟩
      have Ay : S₁.CriticalPointAboveLevel y b :=
        CriticalPointAboveLevel.of_noConnectingTrajectory hyK hyw hbI.2 (by show S.lower + 2 * S.margin ≤ b; linarith [hbI.1]) (hreg b hbI).not_isCriticalPoint
          fun c hc hcI => absurd ((hbelow c hc hcI.2).trans_lt hbI.1) (lt_asymm hcI.1)
      have Cx : ∀ i, S₁.CriticalPointBelowLevel (x i) b := fun i => by
        obtain ⟨hxK, hxidx, hxlt⟩ := hxmem i
        refine CriticalPointBelowLevel.of_noConnectingTrajectory hxK (hwin _ hxK) ((hbelow _ hxK hxlt).trans_lt hbI.1)
          (by show b ≤ S.upper - 2 * S.margin; linarith [hbI.2, hyw.2]) (hreg b hbI).not_isCriticalPoint fun c hc hcI => ?_
        have hclt : S.heightFunction c < S.heightFunction y := hcI.2.trans hbI.2
        have hcle : S.heightFunction c ≤ lo := hbelow c hc hclt
        have hci : ind c = lam := by
          apply le_antisymm
          · by_contra h; push Not at h
            exact absurd (hord y c hyK hc (by show ind y < ind c; rw [← hlam_def]; exact h)) (not_lt.2 hclt.le)
          · by_contra h; push Not at h
            exact absurd (hord c (x i) hc hxK (by show ind c < ind (x i); rw [hxidx]; exact h)) (not_lt.2 hcI.1.le)
        exact hno₁ (x i) c hxK hc hcle (hxidx.trans hci.symm) (fun h => by rw [h] at hcI; exact lt_irrefl _ hcI.1)
      have hmx : ∀ i, negativeIndex (secondDeriv (𝓡 (n + 1)) S₁.heightFunction (x i)) + (m + 1) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
        fun i => by rw [hd]; show ind (x i) + (m + 1) = n + 1; rw [(hxmem i).2.1]; exact hm
      have hly : negativeIndex (secondDeriv (𝓡 (n + 1)) S₁.heightFunction y) = l + 1 := by show ind y = l + 1; rw [← hlam_def]; exact hl
      obtain ⟨ξ₂, hξ₂, hgl₂, heq₂, hno₂⟩ := exists_field_noConnectingTrajectory_family (S := S₁) (b := b) htrans
        hlo (le_of_lt hyw.2) hbI hreg Ay hly hml x Cx hmx hxinj
      refine ⟨ξ₂, hξ₂, hgl₂, fun z hz => heq₂ z fun h => hz ⟨h.1, h.2.trans hbI.2⟩, fun c hc hidx hcy => ?_⟩
      rcases lt_or_gt_of_ne (fun h => hcy (hinj c y hc hyK h)) with hlt | hgt
      · obtain ⟨i, hi⟩ : ∃ i, x i = c := ⟨e ⟨c, hc, hidx, hlt⟩, by simp [hx]⟩
        rw [← hi]; exact hno₂ i
      · exact IsGradientAdaptedField.noConnectingTrajectory_of_lt S.contMDiff_heightFunction hgl₂ hgt
  obtain ⟨ξ', hξ', hgl, heq, hno⟩ := claim (K.ncard) (S.upper) (Set.ncard_le_ncard inter_subset_left hKfin)
  exact ⟨ξ', hξ', hgl, heq, fun c c' hc hc' hidx hne => hno c c' hc hc' (by linarith [(hwin c' hc').2, S.margin_pos]) hidx hne⟩

end GradientSlabData

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

variable {n : ℕ} {C : ManifoldTriad.{u} n}

namespace NondegenerateHeightFunction

variable (T : C.NondegenerateHeightFunction)

lemma exists_criticalValue_margin : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ ∀ z ∈ T.criticalSet, η ≤ T.toFun z ∧ T.toFun z ≤ 1 - η := by
  rcases T.criticalSet.eq_empty_or_nonempty with h | hne
  · exact ⟨1 / 2, by norm_num, le_rfl, fun z hz => by rw [h] at hz; exact absurd hz (notMem_empty _)⟩
  obtain ⟨zm, hzm, hmin⟩ := Set.exists_min_image _ T.toFun T.finite_criticalSet hne
  obtain ⟨zM, hzM, hmax⟩ := Set.exists_max_image _ T.toFun T.finite_criticalSet hne
  have h1 := T.toFun_pos_of_mem_criticalSet hzm
  have h2 := T.toFun_lt_one_of_mem_criticalSet hzM
  refine ⟨min (1 / 2) (min (T.toFun zm) (1 - T.toFun zM)), lt_min (by norm_num) (lt_min h1 (by linarith)), min_le_left _ _,
    fun z hz => ⟨?_, ?_⟩⟩
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (hmin z hz))
  · have := (min_le_right (1 / 2 : ℝ) _).trans (min_le_right (T.toFun zm) (1 - T.toFun zM))
    linarith [hmax z hz]

theorem exists_gradientSlabData (ξ : C.GradientLikeInteriorVectorField T.toFun) :
    ∃ S : GradientSlabData (𝓡 (n + 1)) (ManifoldInterior n C.total), S.heightFunction = T.toFun ∘ Subtype.val ∧ S.vectorField = ξ.vectorField ∧
      ∀ z, z ∈ T.criticalSet → T.toFun z ∈ Ioo (S.lower + 2 * S.margin) (S.upper - 2 * S.margin) := by
  obtain ⟨η, hη, hη2, hηz⟩ := T.exists_criticalValue_margin
  let S : GradientSlabData (𝓡 (n + 1)) (ManifoldInterior n C.total) :=
    { heightFunction := T.toFun ∘ Subtype.val
      vectorField := ξ.vectorField
      lower := η / 4
      upper := 1 - η / 4
      margin := η / 16
      contMDiff_heightFunction := T.contMDiff_comp_val
      contMDiff_vectorField := ξ.contMDiff_vectorField
      isGradientLike := ξ.isGradientLike
      margin_pos := by linarith
      lower_add_two_mul_margin_lt_upper_sub := by linarith
      isCompact_preimage_Icc := isCompact_preimage_comp_interior_val_Icc T.contMDiff.continuous T.toFun_eq_zero_or_eq_one_of_mem_boundary
        (by linarith) (by linarith) }
  refine ⟨S, rfl, rfl, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hηz z hz
  exact ⟨by show η / 4 + 2 * (η / 16) < T.toFun z; linarith, by show T.toFun z < 1 - η / 4 - 2 * (η / 16); linarith⟩

theorem exists_field_noConnectingTrajectory_same_index (ξ : C.GradientLikeInteriorVectorField T.toFun)
    (hord : ∀ x (hx : x ∈ T.criticalSet) y (hy : y ∈ T.criticalSet), T.index x hx < T.index y hy → T.toFun x < T.toFun y)
    (htrans : ∀ r s : ℕ, r + s ≤ n → TransversePositionByIsotopy.{0, 0, u} r s n) :
    ∃ ξ₁ : C.GradientLikeInteriorVectorField T.toFun, ∀ x (hx : x ∈ T.criticalSet) y (hy : y ∈ T.criticalSet),
      T.index x hx = T.index y hy → x ≠ y →
        NoConnectingTrajectory ξ₁.vectorField ⟨x, T.criticalSet_subset_interior hx⟩ ⟨y, T.criticalSet_subset_interior hy⟩ := by
  obtain ⟨S, hF, hξ, hwin⟩ := T.exists_gradientSlabData ξ
  have hcrit : ∀ c : ManifoldInterior n C.total, IsCriticalPoint (𝓡 (n + 1)) S.heightFunction c ↔ (c : C.total) ∈ T.criticalSet := fun c => by
    rw [hF]; exact T.isCriticalPoint_comp_val_iff_mem_criticalSet c
  have hidx : ∀ (c : ManifoldInterior n C.total) (hc : (c : C.total) ∈ T.criticalSet), negativeIndex (secondDeriv (𝓡 (n + 1)) S.heightFunction c) = T.index c hc :=
    fun c hc => by rw [hF]; rfl
  obtain ⟨ξ', hξ', hgl, -, hno⟩ := GradientSlabData.exists_field_noConnectingTrajectory_same_index (S := S) htrans
    (fun c hc => by rw [hF]; exact hwin c ((hcrit c).1 hc))
    (fun c c' hc hc' h => Subtype.ext (T.injOn_criticalPoints ((hcrit c).1 hc) ((hcrit c').1 hc') (by rw [hF] at h; exact h)))
    (fun c c' hc hc' h => by
      rw [hidx c ((hcrit c).1 hc), hidx c' ((hcrit c').1 hc')] at h
      have := hord c ((hcrit c).1 hc) c' ((hcrit c').1 hc') h
      rw [hF]; exact this)
  have hgl' : IsGradientAdaptedField (𝓡 (n + 1)) (T.toFun ∘ Subtype.val) ξ' := hF ▸ hgl
  refine ⟨⟨ξ', hξ', hgl'⟩, fun x hx y hy hidx' hxy => ?_⟩
  refine hno _ _ ((hcrit _).2 hx) ((hcrit _).2 hy) (by rw [hidx _ hx, hidx _ hy, hidx']) fun h => hxy ?_
  exact congrArg Subtype.val h

theorem exists_indexOrdered_field_noConnectingTrajectory (ξ : C.GradientLikeInteriorVectorField T.toFun) (htrans : ∀ r s : ℕ, r + s ≤ n → TransversePositionByIsotopy.{0, 0, u} r s n) :
    ∃ (T₁ : C.NondegenerateHeightFunction) (ξ₁ : C.GradientLikeInteriorVectorField T₁.toFun) (hcrit : T₁.criticalSet = T.criticalSet),
      (∀ z (hz : z ∈ T.criticalSet), T₁.index z (hcrit ▸ hz) = T.index z hz) ∧
      (∀ x (hx : x ∈ T.criticalSet) y (hy : y ∈ T.criticalSet), T.index x hx < T.index y hy → T₁.toFun x < T₁.toFun y) ∧
      ∀ x (hx : x ∈ T.criticalSet) y (hy : y ∈ T.criticalSet), T.index x hx = T.index y hy → x ≠ y →
        NoConnectingTrajectory ξ₁.vectorField ⟨x, T₁.criticalSet_subset_interior (hcrit ▸ hx)⟩ ⟨y, T₁.criticalSet_subset_interior (hcrit ▸ hy)⟩ := by
  obtain ⟨T₁, ξ₀, hcrit, hidx, hord⟩ := T.exists_reordered_lt_of_index_lt ξ htrans
  have hord₁ : ∀ x (hx : x ∈ T₁.criticalSet) y (hy : y ∈ T₁.criticalSet), T₁.index x hx < T₁.index y hy → T₁.toFun x < T₁.toFun y :=
    fun x hx y hy h => hord x (hcrit ▸ hx) y (hcrit ▸ hy) (by rw [← hidx, ← hidx]; exact h)
  obtain ⟨ξ₁, hno⟩ := T₁.exists_field_noConnectingTrajectory_same_index ξ₀ hord₁ htrans
  refine ⟨T₁, ξ₁, hcrit, hidx, hord, fun x hx y hy h hxy => ?_⟩
  exact hno x (hcrit ▸ hx) y (hcrit ▸ hy) (by rw [hidx, hidx]; exact h) hxy

end NondegenerateHeightFunction

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
