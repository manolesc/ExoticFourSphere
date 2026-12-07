import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.CocoreData
import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.CrossingTimeSmoothness
import ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartBallLocalHomology

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Topology

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement NondegenerateHeightFunction

variable {n : ℕ} {C : ManifoldTriad.{0} n} {T : C.NondegenerateHeightFunction} {lam : ℕ} (P : T.CocoreData lam) {ε : ℝ}

namespace NondegenerateHeightFunction.CocoreData

def chartCocore (ε : ℝ) : Set (ManifoldInterior n C.total) :=
  {z | z ∈ P.adaptedChart.chart.source ∧ MemUnstableSubspace lam (P.adaptedChart.chart z) ∧ sumSq (P.adaptedChart.chart z) ≤ ε}

def unstableSphere (ε : ℝ) : Set (ManifoldInterior n C.total) :=
  {z | z ∈ P.adaptedChart.chart.source ∧ MemUnstableSubspace lam (P.adaptedChart.chart z) ∧ sumSq (P.adaptedChart.chart z) = ε}

lemma unstableSphere_subset_chartCocore : P.unstableSphere ε ⊆ P.chartCocore ε := fun _ h => ⟨h.1, h.2.1, h.2.2.le⟩

lemma heightFunction_of_mem_chartCocore {z : ManifoldInterior n C.total} (hz : z ∈ P.chartCocore ε) : P.slabData.heightFunction z = P.slabData.heightFunction P.criticalPoint.toInterior + sumSq (P.adaptedChart.chart z) := by
  rw [P.adaptedChart.eq_add_normalFormQuadratic z hz.1, normalFormQuadratic_of_memUnstableSubspace lam hz.2.1]; rfl

lemma heightFunction_of_mem_unstableSphere {z : ManifoldInterior n C.total} (hz : z ∈ P.unstableSphere ε) : P.slabData.heightFunction z = P.slabData.heightFunction P.criticalPoint.toInterior + ε := by
  rw [P.heightFunction_of_mem_chartCocore (P.unstableSphere_subset_chartCocore hz), hz.2.2]

lemma smul_mem_chart_target_of_sumSq_le {a : ℝ} (w : P.BandWidth a) {y : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)}
    (hy : sumSq y ≤ 2 * w.halfWidth) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    r • y ∈ P.adaptedChart.chart.target := by
  apply w.sumSq_le_subset_target
  show sumSq (r • y) ≤ 2 * w.halfWidth
  have : sumSq (r • y) = r ^ 2 * sumSq y := by simp [sumSq, Finset.mul_sum, mul_pow]
  rw [this]
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
  nlinarith [sumSq_nonneg y]

section

variable {a : ℝ} (w : P.BandWidth a)

lemma chartCocore_eq_image : P.chartCocore w.halfWidth = P.adaptedChart.chart.symm ''
    {y : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) | MemUnstableSubspace lam y ∧ sumSq y ≤ w.halfWidth} := by
  ext z; constructor
  · intro hz
    exact ⟨P.adaptedChart.chart z, ⟨hz.2.1, hz.2.2⟩, P.adaptedChart.chart.left_inv hz.1⟩
  · rintro ⟨y, ⟨hu, hs⟩, rfl⟩
    have hy : y ∈ P.adaptedChart.chart.target := w.sumSq_le_subset_target (show sumSq y ≤ 2 * w.halfWidth by linarith [w.halfWidth_pos])
    refine ⟨P.adaptedChart.chart.map_target hy, ?_, ?_⟩ <;> rw [P.adaptedChart.chart.right_inv hy]
    exacts [hu, hs]

lemma isCompact_memUnstableSubspace_sumSq_le : IsCompact
    {y : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) | MemUnstableSubspace lam y ∧ sumSq y ≤ w.halfWidth} := by
  refine (isCompact_closedBall (0 : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ))
    (Real.sqrt w.halfWidth)).of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {y : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) | MemUnstableSubspace lam y} := by
      have : {y : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) | MemUnstableSubspace lam y} =
          ⋂ i : Fin _, {y | (i : ℕ) < lam → y i = 0} := by
        ext y; simp [MemUnstableSubspace, mem_iInter]
      rw [this]
      exact isClosed_iInter fun i => by
        by_cases hi : (i : ℕ) < lam
        · simp only [hi, forall_true_left]; exact isClosed_eq (continuous_apply i) continuous_const
        · simp [hi]
    have h2 : IsClosed {y : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) | sumSq y ≤ w.halfWidth} :=
      isClosed_le (show Continuous fun y : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) => sumSq y from
        continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const
    exact h1.inter h2
  · intro y hy
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)).trans hy.2)

theorem isCompact_chartCocore : IsCompact (P.chartCocore w.halfWidth) := by
  rw [P.chartCocore_eq_image w]
  exact (isCompact_memUnstableSubspace_sumSq_le P w).image_of_continuousOn (P.adaptedChart.chart.continuousOn_symm.mono fun y hy =>
    w.sumSq_le_subset_target (show sumSq y ≤ 2 * w.halfWidth by linarith [w.halfWidth_pos, hy.2]))

theorem isCompact_unstableSphere : IsCompact (P.unstableSphere w.halfWidth) :=
  (P.isCompact_chartCocore w).of_isClosed_subset
    (by
      have h := P.isCompact_chartCocore w
      have : P.unstableSphere w.halfWidth = P.chartCocore w.halfWidth ∩ {z | P.slabData.heightFunction z = P.slabData.heightFunction P.criticalPoint.toInterior + w.halfWidth} := by
        ext z; constructor
        · intro hz; exact ⟨P.unstableSphere_subset_chartCocore hz, P.heightFunction_of_mem_unstableSphere hz⟩
        · rintro ⟨hz, hF⟩
          refine ⟨hz.1, hz.2.1, ?_⟩
          have hF' : P.slabData.heightFunction z = P.slabData.heightFunction P.criticalPoint.toInterior + w.halfWidth := hF
          have := P.heightFunction_of_mem_chartCocore hz; linarith
      rw [this]
      exact h.isClosed.inter (isClosed_eq P.slabData.contMDiff_heightFunction.continuous continuous_const))
    (P.unstableSphere_subset_chartCocore)

lemma tendsto_flow_negInfinity_of_mem_unstableSphere {σ : ManifoldInterior n C.total} (hσ : σ ∈ P.unstableSphere w.halfWidth) :
    Tendsto (fun t => P.slabData.cutoffFlow t σ) atBot (𝓝 P.criticalPoint.toInterior) :=
  P.adaptedChart.tendsto_flow_backward_of_memUnstableSubspace hσ.1 hσ.2.1 fun r hr =>
    P.smul_mem_chart_target_of_sumSq_le w (by rw [hσ.2.2]; linarith [w.halfWidth_pos]) r hr

lemma unstableSphere_subset_orbitsMeetingLevel : P.unstableSphere w.halfWidth ⊆ P.slabData.orbitsMeetingLevel P.regularLevel := fun σ hσ =>
  (P.flowBoxBelow).mem_orbitsMeetingLevel_of_backward_limit σ (P.tendsto_flow_negInfinity_of_mem_unstableSphere w hσ) fun h => by
    have := P.heightFunction_of_mem_unstableSphere hσ; rw [h] at this; linarith [w.halfWidth_pos]

def unstableSphereFlowOut (ε : ℝ) : Set (ManifoldInterior n C.total) :=
  (fun q : ℝ × ManifoldInterior n C.total => P.slabData.cutoffFlow q.1 q.2) '' {q | q.2 ∈ P.unstableSphere ε ∧ q.1 ∈ Icc 0 (P.slabData.crossingTime P.regularLevel q.2)}

def ascendingPiece (ε : ℝ) : Set (ManifoldInterior n C.total) := P.chartCocore ε ∪ P.unstableSphereFlowOut ε

theorem isCompact_unstableSphereFlowOut : IsCompact (P.unstableSphereFlowOut w.halfWidth) := by
  have hτ : ContinuousOn (P.slabData.crossingTime P.regularLevel) (P.unstableSphere w.halfWidth) :=
    P.regularInteriorLevel_regularLevel.contMDiffOn_crossingTime.continuousOn.mono (P.unstableSphere_subset_orbitsMeetingLevel w)
  have hK : IsCompact {q : ℝ × ManifoldInterior n C.total | q.2 ∈ P.unstableSphere w.halfWidth ∧ q.1 ∈ Icc 0 (P.slabData.crossingTime P.regularLevel q.2)} := by
    have himg : {q : ℝ × ManifoldInterior n C.total | q.2 ∈ P.unstableSphere w.halfWidth ∧ q.1 ∈ Icc 0 (P.slabData.crossingTime P.regularLevel q.2)} =
        (fun r : ℝ × ManifoldInterior n C.total => (r.1 * P.slabData.crossingTime P.regularLevel r.2, r.2)) '' (Icc (0 : ℝ) 1 ×ˢ P.unstableSphere w.halfWidth) := by
      ext q; constructor
      · rintro ⟨hσ, ht0, ht1⟩
        have hτ0 : 0 ≤ P.slabData.crossingTime P.regularLevel q.2 := ht0.trans ht1
        rcases hτ0.eq_or_lt with h0 | hpos
        · refine ⟨(0, q.2), ⟨⟨le_rfl, zero_le_one⟩, hσ⟩, ?_⟩
          ext <;> simp; linarith [h0 ▸ ht1]
        · refine ⟨(q.1 / P.slabData.crossingTime P.regularLevel q.2, q.2), ⟨⟨div_nonneg ht0 hτ0, (div_le_one hpos).2 ht1⟩, hσ⟩, ?_⟩
          ext <;> simp [div_mul_cancel₀ _ hpos.ne']
      · rintro ⟨r, ⟨⟨hr0, hr1⟩, hσ⟩, rfl⟩
        have hτ0 : 0 ≤ P.slabData.crossingTime P.regularLevel r.2 := by
          by_contra hneg
          have hlt : P.slabData.crossingTime P.regularLevel r.2 < 0 := not_le.1 hneg
          have hFσ : P.slabData.heightFunction r.2 < P.regularLevel := by
            rw [P.heightFunction_of_mem_unstableSphere hσ]; have := w.criticalValue_add_lt_level; rw [← P.heightFunction_toInterior_eq] at this; exact this
          have hFτ := P.slabData.heightFunction_flow_crossingTime (P.unstableSphere_subset_orbitsMeetingLevel w hσ)
          have := P.slabData.heightFunction_flow_le_heightFunction (x := r.2) hlt.le
          linarith
        exact ⟨hσ, mul_nonneg hr0 hτ0, by nlinarith⟩
    rw [himg]
    refine (isCompact_Icc.prod (P.isCompact_unstableSphere w)).image_of_continuousOn ?_
    refine ContinuousOn.prodMk ?_ continuous_snd.continuousOn
    exact continuous_fst.continuousOn.mul (hτ.comp continuous_snd.continuousOn fun r hr => (mem_prod.1 hr).2)
  exact hK.image P.slabData.continuous_uncurry_flow

theorem isCompact_ascendingPiece : IsCompact (P.ascendingPiece w.halfWidth) := (P.isCompact_chartCocore w).union (P.isCompact_unstableSphereFlowOut w)

end

section

variable {a : ℝ} (w : P.BandWidth a)

def sphereLevel : ℝ := P.slabData.heightFunction P.criticalPoint.toInterior + w.halfWidth

lemma regularInteriorLevel_sphereLevel : P.slabData.RegularInteriorLevel (P.sphereLevel w) := by
  refine GradientSlabData.RegularInteriorLevel.of_forall_heightFunction_ne ⟨?_, ?_⟩ fun z hz hFz => ?_
  · have := (P.flowBoxBelow).value_mem_Ioo.1; unfold sphereLevel; linarith [w.halfWidth_pos, P.slabData.margin_pos]
  · have h1 := (P.flowBoxBelow).level_lt_upper_sub_margin; have h2 : T.toFun P.criticalPoint.1 + w.halfWidth < P.regularLevel := w.criticalValue_add_lt_level; rw [← P.heightFunction_toInterior_eq] at h2; unfold sphereLevel; linarith
  · have := w.eq_toInterior_of_isCriticalPoint z hz (by
      show P.slabData.heightFunction z ∈ Icc (P.slabData.heightFunction P.criticalPoint.toInterior - w.halfWidth) (P.slabData.heightFunction P.criticalPoint.toInterior + w.halfWidth); rw [hFz]; unfold sphereLevel; constructor <;> linarith [w.halfWidth_pos])
    rw [this] at hFz; unfold sphereLevel at hFz; linarith [w.halfWidth_pos]

def stableCoords (y : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) : EuclideanSpace ℝ (Fin lam) :=
  WithLp.toLp 2 fun j => y (Fin.castLE (by have := P.index_add_coindex; omega) j)

lemma continuous_stableCoords : Continuous (P.stableCoords) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_apply _)

lemma stableCoords_eq_zero_iff (y : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) :
    P.stableCoords y = 0 ↔ MemUnstableSubspace lam y := by
  constructor
  · intro h i hi
    have := congrArg (fun v : EuclideanSpace ℝ (Fin lam) => v ⟨i, hi⟩) h
    simpa [stableCoords] using this
  · intro h; ext j
    simp only [stableCoords, PiLp.toLp_apply, PiLp.zero_apply]
    exact h _ (by rw [Fin.val_castLE]; exact j.2)

def lowerBox : Set (ManifoldInterior n C.total) := {z | z ∈ P.adaptedChart.chart.source ∧ sumSq (P.adaptedChart.chart z) < 2 * w.halfWidth}

lemma isOpen_lowerBox : IsOpen (P.lowerBox w) := by
  have : P.lowerBox w = P.adaptedChart.chart.source ∩ P.adaptedChart.chart ⁻¹' {y | sumSq y < 2 * w.halfWidth} := rfl
  rw [this]
  exact P.adaptedChart.chart.continuousOn.isOpen_inter_preimage P.adaptedChart.chart.open_source
    (isOpen_lt (show Continuous fun y : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) => sumSq y from
      continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
      continuous_const)

def upperBox : Set (ManifoldInterior n C.total) := {z | z ∈ P.slabData.orbitsMeetingLevel (P.sphereLevel w) ∧ P.slabData.levelProjection (P.sphereLevel w) z ∈ P.lowerBox w}

lemma isOpen_upperBox : IsOpen (P.upperBox w) :=
  (P.regularInteriorLevel_sphereLevel w).contMDiffOn_levelProjection.continuousOn.isOpen_inter_preimage (P.regularInteriorLevel_sphereLevel w).isOpen_orbitsMeetingLevel (P.isOpen_lowerBox w)

def flowBox : Set (ManifoldInterior n C.total) :=
  (P.lowerBox w ∩ {z | P.slabData.heightFunction z < P.sphereLevel w}) ∪ (P.upperBox w ∩ {z | P.sphereLevel w < P.slabData.heightFunction z}) ∪ (P.lowerBox w ∩ P.upperBox w)

lemma isOpen_flowBox : IsOpen (P.flowBox w) :=
  (((P.isOpen_lowerBox w).inter (isOpen_lt P.slabData.contMDiff_heightFunction.continuous continuous_const)).union
    ((P.isOpen_upperBox w).inter (isOpen_lt continuous_const P.slabData.contMDiff_heightFunction.continuous))).union
    ((P.isOpen_lowerBox w).inter (P.isOpen_upperBox w))

lemma mem_flowBox_iff (z : ManifoldInterior n C.total) :
    z ∈ P.flowBox w ↔ (P.slabData.heightFunction z ≤ P.sphereLevel w → z ∈ P.lowerBox w) ∧ (P.sphereLevel w ≤ P.slabData.heightFunction z → z ∈ P.upperBox w) := by
  constructor
  · rintro ((⟨h, hlt⟩ | ⟨h, hgt⟩) | ⟨h1, h2⟩)
    · refine ⟨fun _ => h, fun hge => ?_⟩
      exact absurd hlt (not_lt.2 hge)
    · refine ⟨fun hle => absurd hgt (not_lt.2 hle), fun _ => h⟩
    · exact ⟨fun _ => h1, fun _ => h2⟩
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy (P.slabData.heightFunction z) (P.sphereLevel w) with h | h | h
    · exact Or.inl (Or.inl ⟨h1 h.le, h⟩)
    · exact Or.inr ⟨h1 h.le, h2 h.ge⟩
    · exact Or.inl (Or.inr ⟨h2 h.le, h⟩)

def flowBoxCoord (z : ManifoldInterior n C.total) : EuclideanSpace ℝ (Fin lam) :=
  if P.slabData.heightFunction z ≤ P.sphereLevel w then P.stableCoords (P.adaptedChart.chart z) else P.stableCoords (P.adaptedChart.chart (P.slabData.levelProjection (P.sphereLevel w) z))

theorem continuousOn_flowBoxCoord : ContinuousOn (P.flowBoxCoord w) (P.flowBox w) := by
  have hlo : ContinuousOn (fun z => P.stableCoords (P.adaptedChart.chart z)) (P.lowerBox w) :=
    P.continuous_stableCoords.comp_continuousOn (P.adaptedChart.chart.continuousOn.mono fun z hz => hz.1)
  have hhi : ContinuousOn (fun z => P.stableCoords (P.adaptedChart.chart (P.slabData.levelProjection (P.sphereLevel w) z))) (P.upperBox w) :=
    P.continuous_stableCoords.comp_continuousOn ((P.adaptedChart.chart.continuousOn.comp
      ((P.regularInteriorLevel_sphereLevel w).contMDiffOn_levelProjection.continuousOn.mono fun z hz => hz.1) fun z hz => hz.2.1))
  refine (ContinuousOn.if (p := fun z => P.slabData.heightFunction z ≤ P.sphereLevel w) (s := P.flowBox w) ?_ (hlo.mono ?_) (hhi.mono ?_)).congr ?_
  · intro z ⟨hzN, hfr⟩
    have hF : P.slabData.heightFunction z = P.sphereLevel w := by
      have := frontier_le_subset_eq P.slabData.contMDiff_heightFunction.continuous continuous_const hfr
      exact this
    rw [(P.regularInteriorLevel_sphereLevel w).levelProjection_eq_self hF]
  · rintro z ⟨hzN, hz⟩
    refine ((P.mem_flowBox_iff w z).1 hzN).1 ?_
    have hcl : closure {y | P.slabData.heightFunction y ≤ P.sphereLevel w} ⊆ {y | P.slabData.heightFunction y ≤ P.sphereLevel w} :=
      closure_minimal (fun y hy => hy) (isClosed_le P.slabData.contMDiff_heightFunction.continuous continuous_const)
    exact hcl hz
  · rintro z ⟨hzN, hz⟩
    refine ((P.mem_flowBox_iff w z).1 hzN).2 ?_
    have : z ∈ closure {y | ¬ P.slabData.heightFunction y ≤ P.sphereLevel w} := hz
    have hcl : closure {y | ¬ P.slabData.heightFunction y ≤ P.sphereLevel w} ⊆ {y | P.sphereLevel w ≤ P.slabData.heightFunction y} := by
      refine closure_minimal (fun y (hy : ¬ _) => (not_le.1 hy).le) (isClosed_le continuous_const P.slabData.contMDiff_heightFunction.continuous)
    exact hcl this
  · intro z _; rfl

end

section

variable {a : ℝ} (w : P.BandWidth a)

lemma heightFunction_mem_of_mem_chartCocore {z : ManifoldInterior n C.total} (hz : z ∈ P.chartCocore w.halfWidth) : P.slabData.heightFunction z ∈ Icc (P.slabData.heightFunction P.criticalPoint.toInterior) (P.sphereLevel w) := by
  have := P.heightFunction_of_mem_chartCocore hz
  exact ⟨by rw [this]; linarith [sumSq_nonneg (P.adaptedChart.chart z)], by rw [this]; unfold sphereLevel; linarith [hz.2.2]⟩

lemma unstableSphere_subset_orbitsMeetingLevel_sphereLevel : P.unstableSphere w.halfWidth ⊆ P.slabData.orbitsMeetingLevel (P.sphereLevel w) := fun σ hσ =>
  ⟨0, by rw [P.slabData.cutoffFlow_zero]; exact P.heightFunction_of_mem_unstableSphere hσ⟩

lemma levelProjection_sphereLevel_of_mem_unstableSphere {σ : ManifoldInterior n C.total} (hσ : σ ∈ P.unstableSphere w.halfWidth) : P.slabData.levelProjection (P.sphereLevel w) σ = σ :=
  (P.regularInteriorLevel_sphereLevel w).levelProjection_eq_self (P.heightFunction_of_mem_unstableSphere hσ)

lemma mem_unstableSphereFlowOut_iff {z : ManifoldInterior n C.total} :
    z ∈ P.unstableSphereFlowOut w.halfWidth ↔ ∃ σ ∈ P.unstableSphere w.halfWidth, ∃ t ∈ Icc (0 : ℝ) (P.slabData.crossingTime P.regularLevel σ), z = P.slabData.cutoffFlow t σ := by
  constructor
  · rintro ⟨⟨t, σ⟩, ⟨hσ, ht⟩, rfl⟩; exact ⟨σ, hσ, t, ht, rfl⟩
  · rintro ⟨σ, hσ, t, ht, rfl⟩; exact ⟨(t, σ), ⟨hσ, ht⟩, rfl⟩

lemma heightFunction_mem_of_mem_unstableSphereFlowOut {z : ManifoldInterior n C.total} (hz : z ∈ P.unstableSphereFlowOut w.halfWidth) : P.slabData.heightFunction z ∈ Icc (P.sphereLevel w) P.regularLevel := by
  obtain ⟨σ, hσ, t, ht, rfl⟩ := (P.mem_unstableSphereFlowOut_iff w).1 hz
  refine ⟨?_, ?_⟩
  · have h := P.slabData.heightFunction_le_heightFunction_flow (x := σ) ht.1
    rw [P.heightFunction_of_mem_unstableSphere hσ] at h; exact h
  · have h := P.slabData.monotone_heightFunction_flow σ ht.2
    simp only at h
    rw [P.slabData.heightFunction_flow_crossingTime (P.unstableSphere_subset_orbitsMeetingLevel w hσ)] at h; exact h

lemma heightFunction_mem_of_mem_ascendingPiece {z : ManifoldInterior n C.total} (hz : z ∈ P.ascendingPiece w.halfWidth) : P.slabData.heightFunction z ∈ Icc (P.slabData.heightFunction P.criticalPoint.toInterior) P.regularLevel := by
  rcases hz with hz | hz
  · have h := P.heightFunction_mem_of_mem_chartCocore w hz
    have : P.sphereLevel w ≤ P.regularLevel := by have := w.criticalValue_add_lt_level; rw [← P.heightFunction_toInterior_eq] at this; unfold sphereLevel; exact this.le
    exact ⟨h.1, h.2.trans this⟩
  · have h := P.heightFunction_mem_of_mem_unstableSphereFlowOut w hz
    exact ⟨by unfold sphereLevel at h; linarith [h.1, w.halfWidth_pos], h.2⟩

lemma mem_upperBox_of_mem_unstableSphereFlowOut {z : ManifoldInterior n C.total} (hz : z ∈ P.unstableSphereFlowOut w.halfWidth) : z ∈ P.upperBox w := by
  obtain ⟨σ, hσ, t, ht, rfl⟩ := (P.mem_unstableSphereFlowOut_iff w).1 hz
  have hσS := P.unstableSphere_subset_orbitsMeetingLevel_sphereLevel w hσ
  refine ⟨(P.slabData.flow_mem_orbitsMeetingLevel_iff t).2 hσS, ?_⟩
  rw [(P.regularInteriorLevel_sphereLevel w).levelProjection_flow hσS, P.levelProjection_sphereLevel_of_mem_unstableSphere w hσ]
  exact ⟨hσ.1, by rw [hσ.2.2]; linarith [w.halfWidth_pos]⟩

lemma chartCocore_subset_lowerBox : P.chartCocore w.halfWidth ⊆ P.lowerBox w := fun z hz => ⟨hz.1, by linarith [hz.2.2, w.halfWidth_pos]⟩

lemma mem_unstableSphere_of_mem_chartCocore {z : ManifoldInterior n C.total} (hz : z ∈ P.chartCocore w.halfWidth) (hF : P.sphereLevel w ≤ P.slabData.heightFunction z) : z ∈ P.unstableSphere w.halfWidth := by
  refine ⟨hz.1, hz.2.1, le_antisymm hz.2.2 ?_⟩
  have := P.heightFunction_of_mem_chartCocore hz; unfold sphereLevel at hF; linarith

lemma mem_unstableSphere_of_mem_unstableSphereFlowOut {z : ManifoldInterior n C.total} (hz : z ∈ P.unstableSphereFlowOut w.halfWidth) (hF : P.slabData.heightFunction z ≤ P.sphereLevel w) : z ∈ P.unstableSphere w.halfWidth := by
  obtain ⟨σ, hσ, t, ht, rfl⟩ := (P.mem_unstableSphereFlowOut_iff w).1 hz
  have hF' : P.slabData.heightFunction (P.slabData.cutoffFlow t σ) = P.sphereLevel w := le_antisymm hF (P.heightFunction_mem_of_mem_unstableSphereFlowOut w hz).1
  have h0 : P.slabData.heightFunction (P.slabData.cutoffFlow 0 σ) = P.sphereLevel w := by rw [P.slabData.cutoffFlow_zero]; exact P.heightFunction_of_mem_unstableSphere hσ
  have ht0 : t = 0 := (P.regularInteriorLevel_sphereLevel w).time_eq_of_heightFunction_flow_eq hF' h0
  rw [ht0, P.slabData.cutoffFlow_zero]; exact hσ

theorem ascendingPiece_subset_flowBox : P.ascendingPiece w.halfWidth ⊆ P.flowBox w := by
  intro z hz
  rw [P.mem_flowBox_iff w]
  rcases hz with hz | hz
  · refine ⟨fun _ => P.chartCocore_subset_lowerBox w hz, fun hF => ?_⟩
    have hσ := P.mem_unstableSphere_of_mem_chartCocore w hz hF
    exact ⟨P.unstableSphere_subset_orbitsMeetingLevel_sphereLevel w hσ, by rw [P.levelProjection_sphereLevel_of_mem_unstableSphere w hσ]; exact P.chartCocore_subset_lowerBox w hz⟩
  · refine ⟨fun hF => ?_, fun _ => P.mem_upperBox_of_mem_unstableSphereFlowOut w hz⟩
    exact P.chartCocore_subset_lowerBox w (P.unstableSphere_subset_chartCocore (P.mem_unstableSphere_of_mem_unstableSphereFlowOut w hz hF))

theorem flowBoxCoord_eq_zero_iff {z : ManifoldInterior n C.total} (hzN : z ∈ P.flowBox w) (hzb : P.slabData.heightFunction z ≤ P.regularLevel) :
    P.flowBoxCoord w z = 0 ↔ z ∈ P.ascendingPiece w.halfWidth := by
  rw [P.mem_flowBox_iff w] at hzN
  constructor
  · intro h0
    unfold flowBoxCoord at h0
    split_ifs at h0 with hF
    · have hz := hzN.1 hF
      rw [P.stableCoords_eq_zero_iff] at h0
      refine Or.inl ⟨hz.1, h0, ?_⟩
      have := P.adaptedChart.eq_add_normalFormQuadratic z hz.1
      rw [normalFormQuadratic_of_memUnstableSubspace lam h0] at this
      have hs : sumSq (P.adaptedChart.chart z) = P.slabData.heightFunction z - P.slabData.heightFunction P.criticalPoint.toInterior := by rw [this]; simp [sumSq]
      rw [hs]; unfold sphereLevel at hF; linarith
    · have hF' : P.sphereLevel w < P.slabData.heightFunction z := not_le.1 hF
      have hz := hzN.2 hF'.le
      rw [P.stableCoords_eq_zero_iff] at h0
      set σ := P.slabData.levelProjection (P.sphereLevel w) z with hσdef
      have hσ : σ ∈ P.unstableSphere w.halfWidth := by
        refine ⟨hz.2.1, h0, ?_⟩
        have hFσ : P.slabData.heightFunction σ = P.sphereLevel w := P.slabData.heightFunction_levelProjection hz.1
        have := P.adaptedChart.eq_add_normalFormQuadratic σ hz.2.1
        rw [normalFormQuadratic_of_memUnstableSubspace lam h0, hFσ] at this
        unfold sphereLevel at this
        have : sumSq (P.adaptedChart.chart σ) = w.halfWidth := by simp only [sumSq]; linarith
        exact this
      refine Or.inr ((P.mem_unstableSphereFlowOut_iff w).2 ⟨σ, hσ, -P.slabData.crossingTime (P.sphereLevel w) z, ⟨?_, ?_⟩, (P.slabData.flow_neg_crossingTime_levelProjection z).symm⟩)
      · by_contra hneg
        have hpos : 0 < P.slabData.crossingTime (P.sphereLevel w) z := by linarith
        have := P.slabData.heightFunction_le_heightFunction_flow (x := z) hpos.le
        rw [P.slabData.heightFunction_flow_crossingTime hz.1] at this
        linarith
      · by_contra hgt
        have hlt : P.slabData.crossingTime P.regularLevel σ < -P.slabData.crossingTime (P.sphereLevel w) z := not_le.1 hgt
        have hσb := P.unstableSphere_subset_orbitsMeetingLevel w hσ
        have h1 : P.slabData.heightFunction (P.slabData.cutoffFlow (P.slabData.crossingTime P.regularLevel σ) σ) = P.regularLevel := P.slabData.heightFunction_flow_crossingTime hσb
        have h2 : P.slabData.heightFunction (P.slabData.cutoffFlow (-P.slabData.crossingTime (P.sphereLevel w) z) σ) = P.slabData.heightFunction z := by rw [hσdef, P.slabData.flow_neg_crossingTime_levelProjection]
        have hmono := P.slabData.monotone_heightFunction_flow σ hlt.le
        simp only at hmono
        rw [h1, h2] at hmono
        have hFz : P.slabData.heightFunction z = P.regularLevel := le_antisymm hzb hmono
        have := (P.regularInteriorLevel_regularLevel).time_eq_of_heightFunction_flow_eq h1 (h2.trans hFz)
        linarith
  · intro hz
    unfold flowBoxCoord
    split_ifs with hF
    · rw [P.stableCoords_eq_zero_iff]
      rcases hz with hz | hz
      · exact hz.2.1
      · exact (P.mem_unstableSphere_of_mem_unstableSphereFlowOut w hz hF).2.1
    · rw [P.stableCoords_eq_zero_iff]
      rcases hz with hz | hz
      · exact absurd (P.heightFunction_mem_of_mem_chartCocore w hz).2 hF
      · obtain ⟨σ, hσ, t, ht, rfl⟩ := (P.mem_unstableSphereFlowOut_iff w).1 hz
        rw [(P.regularInteriorLevel_sphereLevel w).levelProjection_flow (P.unstableSphere_subset_orbitsMeetingLevel_sphereLevel w hσ), P.levelProjection_sphereLevel_of_mem_unstableSphere w hσ]
        exact hσ.2.1

end

section

open CategoryTheory CategoryTheory.Limits ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology

variable {a : ℝ} (w : P.BandWidth a)
variable (Cat : Type*) [Category Cat] [Abelian Cat] [HasCoproducts.{0} Cat] (R : Cat)

abbrev interiorSet : Set C.total := (𝓡∂ (n + 1)).interior C.total

def ascendingPieceInSublevel : Set ↥(T.toFun ⁻¹' Iic P.regularLevel) := {z | ∃ h : z.1 ∈ interiorSet (C := C), (⟨z.1, h⟩ : ManifoldInterior n C.total) ∈ P.ascendingPiece w.halfWidth}

def flowBoxInSublevel : Set ↥(T.toFun ⁻¹' Iic P.regularLevel) := {z | ∃ h : z.1 ∈ interiorSet (C := C), (⟨z.1, h⟩ : ManifoldInterior n C.total) ∈ P.flowBox w}

lemma ascendingPieceInSublevel_subset_flowBoxInSublevel : P.ascendingPieceInSublevel w ⊆ P.flowBoxInSublevel w := fun _ ⟨h, hz⟩ => ⟨h, P.ascendingPiece_subset_flowBox w hz⟩

lemma isClosed_ascendingPieceInSublevel : IsClosed (P.ascendingPieceInSublevel w) := by
  have hc : IsCompact (Subtype.val '' P.ascendingPiece w.halfWidth : Set C.total) := (P.isCompact_ascendingPiece w).image continuous_subtype_val
  have : P.ascendingPieceInSublevel w = Subtype.val ⁻¹' (Subtype.val '' P.ascendingPiece w.halfWidth : Set C.total) := by
    ext z; constructor
    · rintro ⟨h, hz⟩; exact ⟨⟨z.1, h⟩, hz, rfl⟩
    · rintro ⟨y, hy, hyz⟩
      refine ⟨hyz ▸ y.2, ?_⟩
      have hy' : y = ⟨z.1, hyz ▸ y.2⟩ := Subtype.ext hyz
      rw [hy'] at hy; exact hy
  rw [this]
  exact hc.isClosed.preimage continuous_subtype_val

lemma isOpen_flowBoxInSublevel : IsOpen (P.flowBoxInSublevel w) := by
  have ho : IsOpen (Subtype.val '' P.flowBox w : Set C.total) := isOpen_manifoldInterior.isOpenMap_subtype_val _ (P.isOpen_flowBox w)
  have : P.flowBoxInSublevel w = Subtype.val ⁻¹' (Subtype.val '' P.flowBox w : Set C.total) := by
    ext z; constructor
    · rintro ⟨h, hz⟩; exact ⟨⟨z.1, h⟩, hz, rfl⟩
    · rintro ⟨y, hy, hyz⟩
      refine ⟨hyz ▸ y.2, ?_⟩
      have hy' : y = ⟨z.1, hyz ▸ y.2⟩ := Subtype.ext hyz
      rw [hy'] at hy; exact hy
  rw [this]
  exact ho.preimage continuous_subtype_val

lemma sublevel_subset_compl_ascendingPieceInSublevel (ha : a < T.toFun P.criticalPoint.1) :
    (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic a) : Set ↥(T.toFun ⁻¹' Iic P.regularLevel)) ⊆ (P.ascendingPieceInSublevel w)ᶜ := by
  rintro z (hz : T.toFun z.1 ≤ a) ⟨h, hzA⟩
  have := (P.heightFunction_mem_of_mem_ascendingPiece w hzA).1
  rw [P.heightFunction_eq_toFun z h] at this
  have hc : P.slabData.heightFunction P.criticalPoint.toInterior = T.toFun P.criticalPoint.1 := by have := congrFun P.heightFunction_eq P.criticalPoint.toInterior; simpa using this
  linarith

def flowBoxCoordInSublevel : C(↥(P.flowBoxInSublevel w), EuclideanSpace ℝ (Fin lam)) :=
  ⟨fun z => P.flowBoxCoord w ⟨z.1.1, z.2.1⟩,
    (P.continuousOn_flowBoxCoord w).comp_continuous ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) fun z => z.2.2⟩

lemma flowBoxCoordInSublevel_ne_zero (z : ↥(P.flowBoxInSublevel w)) (hz : z.1 ∈ (P.ascendingPieceInSublevel w)ᶜ) : P.flowBoxCoordInSublevel w z ≠ 0 := fun h0 =>
  hz ⟨z.2.1, (P.flowBoxCoord_eq_zero_iff w z.2.2 (by rw [P.heightFunction_eq_toFun z.1 z.2.1]; exact z.1.2)).1 h0⟩

def flowBoxCoordHomologyMap (k : ℕ) : relativeSingularHomology Cat R (interInclusionRight (X := TopCat.of ↥(T.toFun ⁻¹' Iic P.regularLevel)) (P.ascendingPieceInSublevel w)ᶜ (P.flowBoxInSublevel w)) k ⟶ localHomology Cat R lam k :=
  relativeSingularHomologyMap Cat R (interInclusionRight (X := TopCat.of ↥(T.toFun ⁻¹' Iic P.regularLevel)) (P.ascendingPieceInSublevel w)ᶜ (P.flowBoxInSublevel w)) (puncturedInclusion lam)
    (TopCat.ofHom ⟨fun z => ⟨P.flowBoxCoordInSublevel w ⟨z.1, z.2.2⟩, P.flowBoxCoordInSublevel_ne_zero w ⟨z.1, z.2.2⟩ z.2.1⟩,
      ((P.flowBoxCoordInSublevel w).continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩)
    (TopCat.ofHom (P.flowBoxCoordInSublevel w)) (by rfl) k

def flowBoxExcision (k : ℕ) :
    relativeSingularHomology Cat R (interInclusionRight (X := TopCat.of ↥(T.toFun ⁻¹' Iic P.regularLevel)) (P.ascendingPieceInSublevel w)ᶜ (P.flowBoxInSublevel w)) k ≅
      relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic P.regularLevel)) (P.ascendingPieceInSublevel w)ᶜ) k :=
  excisionIso Cat R (TopCat.of ↥(T.toFun ⁻¹' Iic P.regularLevel)) (P.ascendingPieceInSublevel w)ᶜ (P.flowBoxInSublevel w) (P.isClosed_ascendingPieceInSublevel w).isOpen_compl (P.isOpen_flowBoxInSublevel w)
    (eq_univ_of_forall fun z => (em (z ∈ P.ascendingPieceInSublevel w)).elim (fun h => Or.inr (P.ascendingPieceInSublevel_subset_flowBoxInSublevel w h)) Or.inl) k

def coefficientMap (ha : a < T.toFun P.criticalPoint.1) (k : ℕ) :
    relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic P.regularLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic a))) k ⟶ localHomology Cat R lam k :=
  CategoryStruct.comp (relativeSingularHomologyMap Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic P.regularLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic a)))
      (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic P.regularLevel)) (P.ascendingPieceInSublevel w)ᶜ)
      (subspaceInclusionOfSubset (X := TopCat.of ↥(T.toFun ⁻¹' Iic P.regularLevel)) (P.sublevel_subset_compl_ascendingPieceInSublevel w ha)) (𝟙 _) (by rfl) k)
    (CategoryStruct.comp (P.flowBoxExcision w Cat R k).inv (P.flowBoxCoordHomologyMap w Cat R k))

end

end NondegenerateHeightFunction.CocoreData

namespace IndexWindowData

open CategoryTheory CategoryTheory.Limits ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology

variable {ξ : C.GradientLikeInteriorVectorField T.toFun} {lam0 : ℕ} (D : IndexWindowData T ξ lam0) (p : T.CriticalPointOfIndex lam0) {ε : ℝ}

abbrev chartCocore (ε : ℝ) : Set (ManifoldInterior n C.total) := (D.cocorePoint p).chartCocore ε
abbrev unstableSphere (ε : ℝ) : Set (ManifoldInterior n C.total) := (D.cocorePoint p).unstableSphere ε
abbrev unstableSphereFlowOut (ε : ℝ) : Set (ManifoldInterior n C.total) := (D.cocorePoint p).unstableSphereFlowOut ε
abbrev ascendingPiece (ε : ℝ) : Set (ManifoldInterior n C.total) := (D.cocorePoint p).ascendingPiece ε
omit p in
abbrev leadingCoords (y : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)) : EuclideanSpace ℝ (Fin lam0) :=
  WithLp.toLp 2 fun j => y (Fin.castLE (by have := D.index_add_succ_eq_finrank; omega) j)

lemma heightFunction_eq_of_mem_unstableSphere {z : ManifoldInterior n C.total} (hz : z ∈ D.unstableSphere p ε) : D.gradientSlabData.heightFunction z = D.gradientSlabData.heightFunction p.toInterior + ε :=
  (D.cocorePoint p).heightFunction_of_mem_unstableSphere hz

lemma regularInteriorLevel_upperLevel : D.gradientSlabData.RegularInteriorLevel D.upperLevel := by obtain ⟨p⟩ := D.nonempty_criticalPointOfIndex; exact (D.criticalPointBelowLevel p).regularInteriorLevel

section

variable {a : ℝ} (w : D.toDiscFamily.BandWidth a p)

lemma smul_mem_chart_target_of_sumSq_le {y : (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ)} (hy : sumSq y ≤ 2 * w.width)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : r • y ∈ (D.unstableAdaptedChart p).chart.target :=
  (D.cocorePoint p).smul_mem_chart_target_of_sumSq_le w.toCocorePointWidth hy r hr
lemma unstableSphere_subset_orbitsMeetingWindowLevel : D.unstableSphere p w.width ⊆ D.gradientSlabData.orbitsMeetingLevel D.upperLevel := (D.cocorePoint p).unstableSphere_subset_orbitsMeetingLevel w.toCocorePointWidth
abbrev sphereLevel : ℝ := (D.cocorePoint p).sphereLevel w.toCocorePointWidth
lemma regularInteriorLevel_sphereLevel : D.gradientSlabData.RegularInteriorLevel (D.sphereLevel p w) := (D.cocorePoint p).regularInteriorLevel_sphereLevel w.toCocorePointWidth
abbrev upperFlowBox : Set (ManifoldInterior n C.total) := (D.cocorePoint p).upperBox w.toCocorePointWidth
abbrev flowBox : Set (ManifoldInterior n C.total) := (D.cocorePoint p).flowBox w.toCocorePointWidth
lemma isOpen_flowBox : IsOpen (D.flowBox p w) := (D.cocorePoint p).isOpen_flowBox w.toCocorePointWidth
abbrev flowBoxCoord (z : ManifoldInterior n C.total) : EuclideanSpace ℝ (Fin lam0) := (D.cocorePoint p).flowBoxCoord w.toCocorePointWidth z
theorem continuousOn_flowBoxCoord : ContinuousOn (D.flowBoxCoord p w) (D.flowBox p w) := (D.cocorePoint p).continuousOn_flowBoxCoord w.toCocorePointWidth
lemma heightFunction_mem_of_mem_chartCocore {z : ManifoldInterior n C.total} (hz : z ∈ D.chartCocore p w.width) : D.gradientSlabData.heightFunction z ∈ Icc (D.gradientSlabData.heightFunction p.toInterior) (D.sphereLevel p w) :=
  (D.cocorePoint p).heightFunction_mem_of_mem_chartCocore w.toCocorePointWidth hz
lemma unstableSphere_subset_orbitsMeetingLevelOfWidth : D.unstableSphere p w.width ⊆ D.gradientSlabData.orbitsMeetingLevel (D.sphereLevel p w) := (D.cocorePoint p).unstableSphere_subset_orbitsMeetingLevel_sphereLevel w.toCocorePointWidth
lemma levelProjection_sphereLevel_of_mem_unstableSphere {σ : ManifoldInterior n C.total} (hσ : σ ∈ D.unstableSphere p w.width) : D.gradientSlabData.levelProjection (D.sphereLevel p w) σ = σ :=
  (D.cocorePoint p).levelProjection_sphereLevel_of_mem_unstableSphere w.toCocorePointWidth hσ
lemma mem_unstableSphereFlowOut_iff {z : ManifoldInterior n C.total} :
    z ∈ D.unstableSphereFlowOut p w.width ↔ ∃ σ ∈ D.unstableSphere p w.width, ∃ t ∈ Icc (0 : ℝ) (D.gradientSlabData.crossingTime D.upperLevel σ), z = D.gradientSlabData.cutoffFlow t σ := (D.cocorePoint p).mem_unstableSphereFlowOut_iff w.toCocorePointWidth
lemma mem_upperFlowBox_of_mem_unstableSphereFlowOut {z : ManifoldInterior n C.total} (hz : z ∈ D.unstableSphereFlowOut p w.width) : z ∈ D.upperFlowBox p w := (D.cocorePoint p).mem_upperBox_of_mem_unstableSphereFlowOut w.toCocorePointWidth hz
theorem ascendingPiece_subset_flowBox : D.ascendingPiece p w.width ⊆ D.flowBox p w := (D.cocorePoint p).ascendingPiece_subset_flowBox w.toCocorePointWidth
theorem flowBoxCoord_eq_zero_iff {z : ManifoldInterior n C.total} (hzN : z ∈ D.flowBox p w) (hzb : D.gradientSlabData.heightFunction z ≤ D.upperLevel) :
    D.flowBoxCoord p w z = 0 ↔ z ∈ D.ascendingPiece p w.width := (D.cocorePoint p).flowBoxCoord_eq_zero_iff w.toCocorePointWidth hzN hzb
abbrev ascendingPieceInSublevel : Set ↥(T.toFun ⁻¹' Iic D.upperLevel) := (D.cocorePoint p).ascendingPieceInSublevel w.toCocorePointWidth
abbrev flowBoxInSublevel : Set ↥(T.toFun ⁻¹' Iic D.upperLevel) := (D.cocorePoint p).flowBoxInSublevel w.toCocorePointWidth
lemma ascendingPieceInSublevel_subset_flowBoxInSublevel : D.ascendingPieceInSublevel p w ⊆ D.flowBoxInSublevel p w := (D.cocorePoint p).ascendingPieceInSublevel_subset_flowBoxInSublevel w.toCocorePointWidth
lemma isOpen_flowBoxInSublevel : IsOpen (D.flowBoxInSublevel p w) := (D.cocorePoint p).isOpen_flowBoxInSublevel w.toCocorePointWidth
lemma sublevel_subset_compl_ascendingPieceInSublevel (ha : a < T.toFun p.1) :
    (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic a) : Set ↥(T.toFun ⁻¹' Iic D.upperLevel)) ⊆ (D.ascendingPieceInSublevel p w)ᶜ := (D.cocorePoint p).sublevel_subset_compl_ascendingPieceInSublevel w.toCocorePointWidth ha
abbrev flowBoxCoordInSublevel : C(↥(D.flowBoxInSublevel p w), EuclideanSpace ℝ (Fin lam0)) := (D.cocorePoint p).flowBoxCoordInSublevel w.toCocorePointWidth
lemma flowBoxCoordInSublevel_ne_zero (z : ↥(D.flowBoxInSublevel p w)) (hz : z.1 ∈ (D.ascendingPieceInSublevel p w)ᶜ) : D.flowBoxCoordInSublevel p w z ≠ 0 := (D.cocorePoint p).flowBoxCoordInSublevel_ne_zero w.toCocorePointWidth z hz

variable (Cat : Type*) [Category Cat] [Abelian Cat] [HasCoproducts.{0} Cat] (R : Cat)

abbrev flowBoxCoordHomology (k : ℕ) : relativeSingularHomology Cat R (interInclusionRight (X := TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (D.ascendingPieceInSublevel p w)ᶜ (D.flowBoxInSublevel p w)) k ⟶ localHomology Cat R lam0 k :=
  (D.cocorePoint p).flowBoxCoordHomologyMap w.toCocorePointWidth Cat R k
abbrev flowBoxExcision (k : ℕ) :
    relativeSingularHomology Cat R (interInclusionRight (X := TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (D.ascendingPieceInSublevel p w)ᶜ (D.flowBoxInSublevel p w)) k ≅
      relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (D.ascendingPieceInSublevel p w)ᶜ) k :=
  (D.cocorePoint p).flowBoxExcision w.toCocorePointWidth Cat R k
abbrev coefficient (ha : a < T.toFun p.1) (k : ℕ) :
    relativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic a))) k ⟶ localHomology Cat R lam0 k :=
  (D.cocorePoint p).coefficientMap w.toCocorePointWidth Cat R ha k

end

end IndexWindowData

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
