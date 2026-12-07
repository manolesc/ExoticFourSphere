import MonopoleEquations.CollarDepthCharts.CollarGeometryDefinitions
import MonopoleEquations.QuotientGluingModel.TruncatedHeightHypothesis
import MonopoleEquations.ControlledCharts.ControlledChartEstimates
open scoped ContDiff Topology Real ComplexConjugate
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing.NeckCharts

def IsNearPlusMinusI (w : ℂ) : Prop := |w.re| < 1 / 5 ∧ 4 / 5 < |w.im| ∧ |w.im| < 6 / 5
theorem IsNearPlusMinusI.conj {w : ℂ} (h : IsNearPlusMinusI w) : IsNearPlusMinusI (conj w) := by simpa [IsNearPlusMinusI] using h
theorem IsNearPlusMinusI.norm_bounds {w : ℂ} (h : IsNearPlusMinusI w) : 4 / 5 < ‖w‖ ∧ ‖w‖ < 3 / 2 ∧ 4 / 5 < ‖w - 1‖ ∧ w ≠ 0 ∧ w ≠ 1 := by
  have a := Complex.abs_im_le_norm w
  have b := Complex.abs_im_le_norm (w - 1)
  have c := Complex.norm_le_abs_re_add_abs_im w
  simp only [Complex.sub_im, Complex.one_im, sub_zero] at b
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩ <;> rintro rfl <;> norm_num at h2
def IsNeckFace (D : TubeFace) : Prop := D = .horizontal ∨ D = .horizontalNegDeck

theorem interpolatedNorm_le_one {k : Parameters} (c0 : 0 < k.cutoffRadius) (c1 : k.cutoffRadius < 1 / 1000) (w : ℂ) : k.interpolatedNorm w ≤ 1 := by
  have x0 : 0 ≤ k.cutoffNearOne w := Real.smoothTransition.nonneg _
  have x1 : k.cutoffNearOne w ≤ 1 := Real.smoothTransition.le_one _
  unfold Parameters.interpolatedNorm
  by_cases h : Complex.normSq (w - 1) / k.cutoffRadius ^ 2 < 2
  · rw [div_lt_iff₀ (by positivity), Complex.normSq_eq_norm_sq] at h
    have n1 : ‖w - 1‖ < 1 / 4 := by nlinarith [norm_nonneg (w - 1)]
    have n2 : 1 ≤ ‖w + 1‖ := by
      have := norm_sub_le (w + 1) (w - 1)
      rw [show w + 1 - (w - 1) = 2 by ring] at this
      norm_num at this; linarith
    have : ‖localCoordAtOne w‖ ≤ 1 := by
      unfold localCoordAtOne; rw [norm_div, norm_mul, div_le_one (by linarith)]; norm_num; linarith
    nlinarith [norm_nonneg (localCoordAtOne w)]
  · have : k.cutoffNearOne w = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [not_lt.mp h])
    rw [this]; linarith

variable {g : GluingData}
theorem norm_fst_lt_half_of_mem_verticalTubeDomain (P : g.CutoffProfileProperties) {p : ComplexTwoSpace} (hp : p ∈ verticalTubeDomain g.params) : ‖p.1‖ < 1 / 2 := by
  obtain ⟨d, c0, c1, e⟩ := P.tubeRadius_bounds
  have := Real.sqrt_le_one.mpr (interpolatedNorm_le_one c0 c1 p.2)
  have d0 : 0 < tubeRadius g.params := Real.exp_pos _
  have : g.params.cutoffRadius ^ 4 ≤ 1 := pow_le_one₀ c0.le (by linarith)
  nlinarith [hp.2.1, Real.sqrt_nonneg (g.params.interpolatedNorm p.2)]

theorem tubeChart_not_mem_tube_of_ne (hg : g.IsAdmissible) (P : g.CutoffProfileProperties) {D E : TubeFace} (hD : IsNeckFace D) (hE : E ≠ D) {p : ComplexTwoSpace} (hp : p ∈ tubeDomain g.params D)
    (hw : IsNearPlusMinusI p.2) : tubeChart g.params D p ∉ tube g.params E := by
  rintro ⟨p', hp', e⟩
  obtain ⟨b1, b2, b3, b4, -⟩ := hw.norm_bounds
  have c1 := P.tubeRadius_bounds.2.2.1
  have h := (hg.1.tubeOverlapsAtCorners D E hE.symm p hp p' hp').mp e.symm
  have I : p' ∈ verticalTubeDomain g.params → ¬ IsCornerZeroInfinity p p' := fun hv h => by have := norm_fst_lt_half_of_mem_verticalTubeDomain P hv; rw [← h.2] at this; linarith
  have II : p' ∈ verticalTubeDomain g.params → ¬ IsCornerInfinityZero p p' := fun hv h => by
    have := norm_fst_lt_half_of_mem_verticalTubeDomain P hv
    rw [h.1, norm_neg, norm_inv, inv_lt_comm₀ (by linarith) (by norm_num)] at this
    norm_num at this; linarith
  have N : ¬ IsNodeCorner g.params p p' := fun h => by linarith [h.1]
  rcases hD with rfl | rfl <;> cases E <;> simp only [IsCornerGluing, or_false] at h <;>
    first | exact I hp' h | exact II hp' h | exact N h

def IsNeckPoint (g : GluingData) (u : ComplexTwoSpace) : Prop := ∃ D, IsNeckFace D ∧ ∃ p ∈ g.normalizedTubeDomain D, IsNearPlusMinusI p.2 ∧ g.normalizedTubeChart D p = u
theorem fromNormalized_snd {D : TubeFace} (hD : IsNeckFace D) (p : ComplexTwoSpace) : (g.fromNormalized D p).2 = p.2 := by rcases hD with rfl | rfl <;> rfl
theorem eq_of_normalizedTubeChart_eq (hg : g.IsAdmissible) (P : g.CutoffProfileProperties) (S : g.NormalizedTubeChartProperties) {D E : TubeFace} (hD : IsNeckFace D) {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D)
    (hw : IsNearPlusMinusI p.2) (hp' : p' ∈ g.normalizedTubeDomain E) (e : g.normalizedTubeChart E p' = g.normalizedTubeChart D p) : E = D ∧ p' = p := by
  by_cases h : E = D
  · subst h; exact ⟨rfl, S.injOn_normalizedTubeChart E hp' hp e⟩
  · exact absurd ⟨_, hp'.2.2, e⟩ (tubeChart_not_mem_tube_of_ne hg P hD h hp.2.2 (by rwa [fromNormalized_snd hD]))
theorem not_inSector_of_isNeckPoint (hg : g.IsAdmissible) (P : g.CutoffProfileProperties) {u : ComplexTwoSpace} (h : IsNeckPoint g u) (i : Fin 6) (κ : ComplexTwoSpace) : ¬ g.InSector i u κ := by
  obtain ⟨D, hD, p, hp, hw, rfl⟩ := h
  rintro ⟨-, p', hp', e, -⟩
  refine tubeChart_not_mem_tube_of_ne hg P hD ?_ hp.2.2 (by rwa [fromNormalized_snd hD]) ⟨p', hp', e⟩
  rcases hD with rfl | rfl <;> fin_cases i <;> simp [GluingData.sectors]
theorem normalizedTubeChart_mem_middleDomain (hg : g.IsAdmissible) (P : g.CutoffProfileProperties) (S : g.NormalizedTubeChartProperties) {D : TubeFace} (hD : IsNeckFace D) {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D)
    (hw : IsNearPlusMinusI p.2) (hl : -1 < g.scaledLogNorm p.1) : g.normalizedTubeChart D p ∈ g.middleDomain :=
  ⟨S.mapsTo_normalizedTubeChart D hp, fun E p' hp' e => by rwa [(eq_of_normalizedTubeChart_eq hg P S hD hp hw hp' e).2],
    fun i κ h => absurd h (not_inSector_of_isNeckPoint hg P ⟨D, hD, p, hp, hw, rfl⟩ i κ)⟩

theorem eq_or_pairGluingSymm_of_relAfterSectors_of_invariant (Q : LabeledPiece × ComplexTwoSpace → Prop) (h1 : ∀ a b, Q a → g.PairGluingSymm a b → Q b) (h2 : ∀ a b, Q a → ¬ g.FoldGluing a b)
    (h3 : ∀ a b, Q a → ¬ g.SectorGluingSymm a b) {a b : LabeledPiece × ComplexTwoSpace} (ha : Q a) (h : g.RelAfterSectors a b) : a = b ∨ g.PairGluingSymm a b := by
  have r1 : ∀ b, g.RelAfterWalls a b → a = b ∨ g.PairGluingSymm a b := by
    rintro b (h | ⟨a', b', h, h', h''⟩)
    · exact Or.inl h.2
    · rw [h.2, ← h''.2]; exact Or.inr h'
  have q1 : ∀ b, g.RelAfterWalls a b → Q b := fun b h => (r1 b h).elim (fun e => e ▸ ha) (h1 a b ha)
  have r2 : ∀ b, g.RelAfterFolds a b → g.RelAfterWalls a b := by
    rintro b (h | ⟨a', b', h, h', -⟩)
    · exact h
    · exact absurd h' (h2 _ _ (q1 _ h))
  rcases h with h | ⟨a', b', h, h', -⟩
  · exact r1 _ (r2 _ h)
  · exact absurd h' (h3 _ _ (q1 _ (r2 _ h)))

theorem horizontalGluingMap_of_pairGluingSymm (hg : g.IsAdmissible) (P : g.CutoffProfileProperties) (S : g.NormalizedTubeChartProperties) {a b : LabeledPiece × ComplexTwoSpace} {D : TubeFace} (hD : IsNeckFace D) {p : ComplexTwoSpace}
    (hp : p ∈ g.normalizedTubeDomain D) (hw : IsNearPlusMinusI p.2) (e : g.normalizedTubeChart D p = a.2) (h : g.PairGluingSymm a b) : b.1.1 = .middle ∧
    ((D = .horizontal ∧ horizontalGluingMap p ∈ g.normalizedTubeDomain .horizontalNegDeck ∧ g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap p) = b.2) ∨
      (D = .horizontalNegDeck ∧ ∃ p' ∈ g.normalizedTubeDomain .horizontal, horizontalGluingMap p' = p ∧ g.normalizedTubeChart .horizontal p' = b.2)) := by
  rcases h with (h | h) | (h | h) <;> obtain ⟨m1, m2, -, -, -, q, hq, q', hq', e1, e2, -, e3⟩ := h
  · obtain ⟨rfl, rfl⟩ := eq_of_normalizedTubeChart_eq hg P S hD hp hw hq (e1.trans e.symm)
    subst e3; exact ⟨m2, Or.inl ⟨rfl, hq', e2⟩⟩
  · obtain ⟨rfl, -⟩ := eq_of_normalizedTubeChart_eq hg P S hD hp hw hq (e1.trans e.symm); simp [IsNeckFace] at hD
  · obtain ⟨rfl, rfl⟩ := eq_of_normalizedTubeChart_eq hg P S hD hp hw hq' (e2.trans e.symm)
    exact ⟨m1, Or.inr ⟨rfl, q, hq, e3.symm, e1⟩⟩
  · obtain ⟨rfl, -⟩ := eq_of_normalizedTubeChart_eq hg P S hD hp hw hq' (e2.trans e.symm); simp [IsNeckFace] at hD

theorem eq_or_pairGluingSymm_of_relAfterSectors_of_isNeckPoint (hg : g.IsAdmissible) (P : g.CutoffProfileProperties) (S : g.NormalizedTubeChartProperties) {a b : LabeledPiece × ComplexTwoSpace} (hM : a.1.1 = .middle) (ha : IsNeckPoint g a.2)
    (h : g.RelAfterSectors a b) : a = b ∨ g.PairGluingSymm a b := by
  refine eq_or_pairGluingSymm_of_relAfterSectors_of_invariant (fun a => a.1.1 = .middle ∧ IsNeckPoint g a.2) ?_ ?_ ?_ ⟨hM, ha⟩ h
  · rintro a b ⟨-, D, hD, p, hp, hw, e⟩ h
    obtain ⟨m, ⟨-, h1, h2⟩ | ⟨-, p', h1, rfl, h2⟩⟩ := horizontalGluingMap_of_pairGluingSymm hg P S hD hp hw e h
    · exact ⟨m, .horizontalNegDeck, Or.inr rfl, _, h1, hw.conj, h2⟩
    · exact ⟨m, .horizontal, Or.inl rfl, _, h1, by simpa [horizontalGluingMap] using hw.conj, h2⟩
  · rintro a b ⟨-, D, hD, p, hp, hw, e⟩ (h | h | h | h) <;>
      obtain ⟨-, -, -, -, -, q, hq, -, -, e1, -⟩ := h <;>
      obtain ⟨rfl, -⟩ := eq_of_normalizedTubeChart_eq hg P S hD hp hw hq (e1.trans e.symm) <;> simp [IsNeckFace] at hD
  · rintro a b ⟨m, hn⟩ (⟨i, -, -, -, -, -, h⟩ | ⟨i, -, h, -⟩)
    · exact not_inSector_of_isNeckPoint hg P hn i _ h
    · rw [m] at h; fin_cases i <;> simp [GluingData.sectors] at h

def IsFarFromWalls (g : GluingData) (u : ComplexTwoSpace) : Prop := u ∈ genericLocus ∧ ∀ D, ∀ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u → 50 < g.scaledLogNorm p.1
theorem le_scaledLogNormRadius_of_inSector_of_isFarFromWalls (N : g.FromNormalizedProperties) (B : g.TubeNeighborProperties) {u : ComplexTwoSpace} (h : IsFarFromWalls g u) {i : Fin 6} {κ : ComplexTwoSpace} (hs : g.InSector i u κ) :
    40 ≤ g.scaledLogNormRadius κ := by
  obtain ⟨⟨q', hq', e'⟩, q, hq, e, -⟩ := id hs
  obtain ⟨p, hp, rfl⟩ := N.exists_fromNormalized_eq _ q hq
  obtain ⟨p', hp', rfl⟩ := N.exists_fromNormalized_eq _ q' hq'
  have ne : (g.sectors i).chartFace ≠ (g.sectors i).adjacentFace := by fin_cases i <;> simp [GluingData.sectors]
  obtain ⟨j, hj, -, hk⟩ := B.neighbor_of_normalizedTubeChart_eq _ _ ne p hp p' hp' (e.trans e'.symm)
  have r := h.2 _ p hp e
  have k := (hk i κ (by rw [GluingData.normalizedTubeChart, e]; exact hs)).2.2
  rw [GluingData.scaledLogNormRadius, k]
  by_contra hc
  push Not at hc
  generalize g.scaledLogNorm p.1 = ρ at r hc
  revert hc hj
  generalize g.neighborOffset (g.sectors i).chartFace j p.2 = x
  fin_cases i <;> fin_cases j <;> simp [GluingData.sectors, neighbor, logCellCoords, Prod.norm_def, abs_lt] <;> intros <;> linarith
theorem mem_middleDomain_of_isFarFromWalls (N : g.FromNormalizedProperties) (B : g.TubeNeighborProperties) {u : ComplexTwoSpace} (h : IsFarFromWalls g u) : u ∈ g.middleDomain :=
  ⟨h.1, fun D p hp e => by linarith [h.2 D p hp e], fun i κ hs => by linarith [le_scaledLogNormRadius_of_inSector_of_isFarFromWalls N B h hs]⟩
theorem scaledLogNorm_neg_inv (z : ℂ) : g.scaledLogNorm (-(conj z)⁻¹) = -g.scaledLogNorm z ∧ g.scaledLogNorm (-z⁻¹) = -g.scaledLogNorm z := by
  simp [GluingData.scaledLogNorm, logNorm, neg_div]
theorem eq_of_relAfterSectors_of_isFarFromWalls (N : g.FromNormalizedProperties) (B : g.TubeNeighborProperties) {a b : LabeledPiece × ComplexTwoSpace} (hM : a.1.1 = .middle) (ha : IsFarFromWalls g a.2) (h : g.RelAfterSectors a b) :
    a = b := by
  have n1 : ∀ a b : LabeledPiece × ComplexTwoSpace, IsFarFromWalls g a.2 → ¬ g.PairGluingSymm a b := by
    rintro a b ha ((h | h) | (h | h)) <;> obtain ⟨-, -, -, m, -, q, hq, q', hq', e1, e2, l, e3⟩ := h
    · linarith [ha.2 _ q hq e1]
    · linarith [ha.2 _ q hq e1]
    · have := ha.2 _ q' hq' e2; have := m.2.1 _ q hq e1; have := (scaledLogNorm_neg_inv (g := g) q.1).1
      subst e3; simp only [horizontalGluingMap] at *; linarith
    · have := ha.2 _ q' hq' e2; have := m.2.1 _ q hq e1; have := (scaledLogNorm_neg_inv (g := g) q.1).2
      subst e3; simp only [verticalGluingMap] at *; linarith
  refine (eq_or_pairGluingSymm_of_relAfterSectors_of_invariant (fun a => a.1.1 = .middle ∧ IsFarFromWalls g a.2) (fun a b ha h => absurd h (n1 a b ha.2)) ?_ ?_ ⟨hM, ha⟩ h).elim id
    fun h => absurd h (n1 a b ha)
  · rintro a b ⟨-, ha⟩ (h | h | h | h) <;> obtain ⟨-, -, -, -, -, q, hq, -, -, e1, -, l, -⟩ := h <;>
      linarith [ha.2 _ q hq e1]
  · rintro a b ⟨m, hn⟩ (⟨i, -, -, -, -, hK, h⟩ | ⟨i, -, h, -⟩)
    · linarith [le_scaledLogNormRadius_of_inSector_of_isFarFromWalls N B hn h, hK.2.2]
    · rw [m] at h; fin_cases i <;> simp [GluingData.sectors] at h

theorem isFarFromWalls_of_relativeNormalSize_gt [Fact TruncatedHeightProperties] [Fact AdmissiblePushMonotone] (hg : g.IsAdmissible) (S : g.NormalizedTubeChartProperties) (N : g.FromNormalizedProperties) (M : g.MiddleDomainProperties) {u : ComplexTwoSpace}
    (hu : u ∈ genericLocus) (h : ∀ D, ∀ p ∈ tubeDomain g.params D, tubeChart g.params D p = u → Real.exp (-g.depth / 100) < relativeNormalSize g.params D p) : IsFarFromWalls g u := by
  have pp : u ∈ g.setOfLogRadiusGe 1 := by
    refine ((((Fact.out : AdmissiblePushMonotone) g hg).forall_le_rhoT_iff_mem_setOfLogRadiusGe 1 (by norm_num) le_rfl u hu).1).mp fun D => ?_
    obtain ⟨h1, -, h3, h4, -⟩ := (Fact.out : TruncatedHeightProperties) g hg D
    by_cases hT : u ∈ tube g.params D
    · rw [← S.image_normalizedTubeChart] at hT
      obtain ⟨p, hp, rfl⟩ := hT
      rw [h3 p hp]
      refine le_min (le_of_lt (lt_of_not_ge fun hc => ?_)) (by norm_num)
      linarith [(h1 p (N.fst_ne_zero_of_mem_normalizedTubeDomain D p hp) hp.1 hp.2.1 (by linarith)).2, h D _ hp.2.2 rfl]
    · rw [h4 u hT]; norm_num
  refine ⟨hu, fun D p hp e => M.lt_scaledLogNorm_of_le_relativeNormalSize D p hp ?_ (h D _ hp.2.2 e).le⟩
  rw [e]; exact ⟨hu, fun D p hp e => by linarith [pp.2 D p hp e]⟩

theorem exists_lt_relativeNormalSize_of_isCompact {k : Parameters} (hk : TubeAtlas k) {K : Set ComplexTwoSpace} (hK : IsCompact K) (hM : K ⊆ genericLocus) :
    ∃ m > 0, ∀ u ∈ K, ∀ D, ∀ p ∈ tubeDomain k D, tubeChart k D p = u → m < relativeNormalSize k D p := by
  have d0 : 0 < tubeRadius k := Real.exp_pos _
  have loc : ∀ u ∈ K, ∀ᶠ z : ℝ × ComplexTwoSpace in 𝓝 (0, u), ∀ D, ∀ p ∈ tubeDomain k D, tubeChart k D p = z.2 → z.1 < relativeNormalSize k D p := by
    intro u hu
    refine eventually_all.mpr fun D => ?_
    obtain ⟨m, m0, m1, hm⟩ : ∃ m, 0 < m ∧ m < tubeRadius k ∧ u ∉ tubeChart k D '' {p | p ∈ tubeDomain k D ∧ relativeNormalSize k D p ≤ m} := by
      by_cases h : ∃ p ∈ tubeDomain k D, tubeChart k D p = u
      · obtain ⟨p, hp, e⟩ := h
        have r0 : 0 < relativeNormalSize k D p := by
          have v : p ∈ verticalTubeDomain k → 0 < ‖p.1‖ / Real.sqrt (k.interpolatedNorm p.2) := fun h => by
            have := norm_pos_iff.mpr h.1
            exact div_pos this ((mul_pos_iff_of_pos_left d0).mp (this.trans h.2.1))
          have w : p ∈ horizontalTubeDomain k → 0 < ‖p.1‖ * max 1 ‖p.2‖ := fun h =>
            mul_pos (norm_pos_iff.mpr h.1) (lt_max_of_lt_left one_pos)
          cases D <;> first | exact v hp | exact w hp
        refine ⟨min (relativeNormalSize k D p) (tubeRadius k) / 2, by positivity, by linarith [min_le_right (relativeNormalSize k D p) (tubeRadius k)], ?_⟩
        rintro ⟨p', hp', e'⟩
        have := (hk.tubesAreOpenCharts D).2.2.1 hp'.1 hp (e'.trans e.symm)
        subst this
        linarith [hp'.2, min_le_left (relativeNormalSize k D p') (tubeRadius k)]
      · exact ⟨tubeRadius k / 2, by positivity, by linarith, fun ⟨p, hp, e⟩ => h ⟨p, hp.1, e⟩⟩
    refine ((eventually_lt_nhds m0).prod_nhds (hk.smallTubesAreClosed D m m1 u (hM hu) hm)).mono fun z hz p hp e => ?_
    exact lt_of_lt_of_le hz.1 (le_of_lt (lt_of_not_ge fun hc => hz.2 ⟨p, ⟨hp, hc⟩, e⟩))
  obtain ⟨m, h, m0⟩ := (((hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ)) (P := fun t u =>
    ∀ D, ∀ p ∈ tubeDomain k D, tubeChart k D p = u → t < relativeNormalSize k D p) loc).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  exact ⟨m, m0, h⟩
end MonopoleEquations.BubbleGluing.NeckCharts
