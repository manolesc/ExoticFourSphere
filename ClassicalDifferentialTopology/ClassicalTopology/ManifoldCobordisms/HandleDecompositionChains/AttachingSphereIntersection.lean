import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.DiscBoundaryConnectingHom
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.IntersectionCancellation.TransverseCoincidence
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.FinitePointLocalization
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Topology

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement NondegenerateHeightFunction

variable {n : ℕ} {C : ManifoldTriad.{0} n} {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun} {lam0 : ℕ}
  (D : IndexWindowData T ξ lam0) (p : T.CriticalPointOfIndex lam0) {a : ℝ} (w : D.toDiscFamily.BandWidth a p)

namespace IndexWindowData

def unstableRayPoint (r : ℝ) (v : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) : ManifoldInterior n C.total := (D.unstableAdaptedChart p).chart.symm (r • unstableCoordEmbedding lam0 (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank v)

omit p w in
lemma sumSq_unstableCoordEmbedding (v : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) : sumSq (unstableCoordEmbedding lam0 (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank v) = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  unfold sumSq
  have hd : lam0 + (D.unstableSphereDim + 1) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := D.index_add_succ_eq_finrank
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun i : Fin _ => lam0 ≤ (i : ℕ)))
    (fun i _ hi => by
      rw [Finset.mem_filter, not_and] at hi
      rw [unstableCoordEmbedding_apply_of_lt lam0 (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank v (not_le.1 (hi (Finset.mem_univ _)))]; simp)]
  refine Finset.sum_nbij' (fun i => ⟨(i : ℕ) - lam0, by have := i.2; omega⟩) (fun j => ⟨(j : ℕ) + lam0, by have := j.2; omega⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_univ _
  · intro j _; simp
  · intro i hi; rw [Finset.mem_filter] at hi; ext; simp; omega
  · intro j _; ext; simp
  · intro i hi
    rw [Finset.mem_filter] at hi
    rw [unstableCoordEmbedding_apply_of_le lam0 (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank v hi.2, Real.norm_eq_abs, sq_abs]

lemma levelProjection_unstableRayPoint_eq {r r' : ℝ} (hr : 0 < r') (hrr : r' ≤ r) (v : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1)))
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, s • (r • unstableCoordEmbedding lam0 (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank v) ∈ (D.unstableAdaptedChart p).chart.target)
    (hSat : D.unstableRayPoint p r' v ∈ D.gradientSlabData.orbitsMeetingLevel D.upperLevel) : D.gradientSlabData.levelProjection D.upperLevel (D.unstableRayPoint p r v) = D.gradientSlabData.levelProjection D.upperLevel (D.unstableRayPoint p r' v) := by
  have hr0 : 0 < r := hr.trans_le hrr
  have ht : r • unstableCoordEmbedding lam0 (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank v ∈ (D.unstableAdaptedChart p).chart.target := by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
  have hx : D.unstableRayPoint p r v ∈ (D.unstableAdaptedChart p).chart.source := (D.unstableAdaptedChart p).chart.map_target ht
  have hΦ : (D.unstableAdaptedChart p).chart (D.unstableRayPoint p r v) = r • unstableCoordEmbedding lam0 (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank v := (D.unstableAdaptedChart p).chart.right_inv ht
  have hu : MemUnstableSubspace lam0 ((D.unstableAdaptedChart p).chart (D.unstableRayPoint p r v)) := by
    rw [hΦ]; intro j hj; simp [unstableCoordEmbedding_apply_of_lt lam0 (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank v hj]
  set s := Real.log (r' / r) with hs
  have hs0 : s ≤ 0 := Real.log_nonpos (div_pos hr hr0).le ((div_le_one hr0).2 hrr)
  have hexp : Real.exp s * r = r' := by rw [hs, Real.exp_log (div_pos hr hr0)]; field_simp
  have hθ := (D.unstableAdaptedChart p).flow_eq_symm_exp_smul_of_memUnstableSubspace hx hu (by rw [hΦ]; exact hseg) hs0
  have heq : D.unstableRayPoint p r' v = D.gradientSlabData.cutoffFlow s (D.unstableRayPoint p r v) := by
    rw [hθ, hΦ, unstableRayPoint, smul_smul, hexp]
  have hSat' : D.unstableRayPoint p r v ∈ D.gradientSlabData.orbitsMeetingLevel D.upperLevel := by rw [heq, D.gradientSlabData.flow_mem_orbitsMeetingLevel_iff] at hSat; exact hSat
  rw [heq, (D.regularInteriorLevel_upperLevel).levelProjection_flow hSat']

lemma unstableChartMap_eq_unstableRayPoint (u : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) :
    (D.unstableAdaptedChart p).unstableChartMap D.index_add_succ_eq_finrank (D.unstableSphereRadius p) u = D.unstableRayPoint p (D.unstableSphereRadius p) u := by
  rw [GradientSlabData.AdaptedChart.unstableChartMap, GradientSlabData.AdaptedChart.scaledUnstableEmbedding_apply, map_smul]; rfl

lemma smul_mem_chart_target_of_unstableSphereRadius (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    s • ((D.unstableSphereRadius p) • unstableCoordEmbedding lam0 (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank u.1) ∈ (D.unstableAdaptedChart p).chart.target := by
  apply (D.unstableSphereRadii p).closedBall_subset_target
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg ((D.unstableSphereRadii p).radius_pos.trans (D.unstableSphereRadii p).radius_lt_chartRadius).le]
  intro i
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hi : (i : ℕ) < lam0
  · rw [unstableCoordEmbedding_apply_of_lt lam0 (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank u.1 hi]; simp [((D.unstableSphereRadii p).radius_pos.trans (D.unstableSphereRadii p).radius_lt_chartRadius).le]
  · rw [unstableCoordEmbedding_apply_of_le lam0 (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank u.1 (not_lt.1 hi), Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hs.1,
      abs_of_pos (D.unstableSphereRadii p).radius_pos]
    have hu : |u.1 ⟨i - lam0, by have := i.2; have := D.index_add_succ_eq_finrank; omega⟩| ≤ 1 := by
      have h1 := PiLp.norm_apply_le u.1 ⟨i - lam0, by have := i.2; have := D.index_add_succ_eq_finrank; omega⟩
      rw [norm_eq_of_mem_sphere u, Real.norm_eq_abs] at h1; exact h1
    calc s * (D.unstableSphereRadius p * |u.1 ⟨i - lam0, _⟩|) ≤ 1 * (D.unstableSphereRadius p * 1) := by
          apply mul_le_mul hs.2 (by nlinarith [abs_nonneg (u.1 ⟨i - lam0, by have := i.2; have := D.index_add_succ_eq_finrank; omega⟩), (D.unstableSphereRadii p).radius_pos])
            (mul_nonneg (D.unstableSphereRadii p).radius_pos.le (abs_nonneg _)) zero_le_one
      _ ≤ D.unstableChartRadius p := by rw [one_mul, mul_one]; exact (D.unstableSphereRadii p).radius_lt_chartRadius.le

lemma smul_mem_chart_target_of_sqrt_width (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    s • (Real.sqrt w.width • unstableCoordEmbedding lam0 (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank u.1) ∈ (D.unstableAdaptedChart p).chart.target := by
  apply w.sumSq_le_subset_target
  show sumSq _ ≤ 2 * w.width
  rw [smul_smul, ← map_smul, D.sumSq_unstableCoordEmbedding, norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg hs.1, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt w.width_pos.le]
  have : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  nlinarith [w.width_pos]

lemma unstableRayPoint_sqrt_width_mem_unstableSphere (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1) :
    D.unstableRayPoint p (Real.sqrt w.width) u.1 ∈ D.unstableSphere p w.width := by
  have ht : Real.sqrt w.width • unstableCoordEmbedding lam0 (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank u.1 ∈ (D.unstableAdaptedChart p).chart.target := by
    simpa using D.smul_mem_chart_target_of_sqrt_width p w u 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨(D.unstableAdaptedChart p).chart.map_target ht, ?_, ?_⟩ <;> rw [unstableRayPoint, (D.unstableAdaptedChart p).chart.right_inv ht]
  · intro i hi; simp [unstableCoordEmbedding_apply_of_lt lam0 (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank u.1 hi]
  · rw [← map_smul, D.sumSq_unstableCoordEmbedding, norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt w.width_pos.le]

theorem criticalPointBelowLevel_unstableSphere_eq_levelProjection (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1) :
    ((D.criticalPointBelowLevel p).unstableSphere (D.unstableAdaptedChart p) D.index_add_succ_eq_finrank (D.unstableSphereRadii p) u).1 = D.gradientSlabData.levelProjection D.upperLevel (D.unstableRayPoint p (Real.sqrt w.width) u.1) := by
  show D.gradientSlabData.levelProjection D.upperLevel ((D.unstableAdaptedChart p).unstableChartMap D.index_add_succ_eq_finrank (D.unstableSphereRadius p) u) = _
  rw [D.unstableChartMap_eq_unstableRayPoint p]
  have hSat₁ : D.unstableRayPoint p (D.unstableSphereRadius p) u.1 ∈ D.gradientSlabData.orbitsMeetingLevel D.upperLevel := by
    rw [← D.unstableChartMap_eq_unstableRayPoint p]; exact (D.criticalPointBelowLevel p).unstableChartMap_mem_orbitsMeetingLevel D.index_add_succ_eq_finrank (D.unstableSphereRadii p) u
  have hSat₂ : D.unstableRayPoint p (Real.sqrt w.width) u.1 ∈ D.gradientSlabData.orbitsMeetingLevel D.upperLevel := D.unstableSphere_subset_orbitsMeetingWindowLevel p w (D.unstableRayPoint_sqrt_width_mem_unstableSphere p w u)
  rcases le_total (Real.sqrt w.width) (D.unstableSphereRadius p) with h | h
  · exact D.levelProjection_unstableRayPoint_eq p (Real.sqrt_pos.2 w.width_pos) h u.1 (D.smul_mem_chart_target_of_unstableSphereRadius p u) hSat₂
  · exact (D.levelProjection_unstableRayPoint_eq p (D.unstableSphereRadii p).radius_pos h u.1 (D.smul_mem_chart_target_of_sqrt_width p w u) hSat₁).symm

theorem criticalPointBelowLevel_unstableSphere_mem_ascendingPiece (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1) :
    ((D.criticalPointBelowLevel p).unstableSphere (D.unstableAdaptedChart p) D.index_add_succ_eq_finrank (D.unstableSphereRadii p) u).1 ∈ D.ascendingPiece p w.width := by
  rw [D.criticalPointBelowLevel_unstableSphere_eq_levelProjection p w u]
  have hσ := D.unstableRayPoint_sqrt_width_mem_unstableSphere p w u
  refine Or.inr ((D.mem_unstableSphereFlowOut_iff p w).2 ⟨_, hσ, D.gradientSlabData.crossingTime D.upperLevel _, ⟨?_, le_rfl⟩, rfl⟩)
  by_contra hneg
  have hlt : D.gradientSlabData.crossingTime D.upperLevel (D.unstableRayPoint p (Real.sqrt w.width) u.1) < 0 := not_le.1 hneg
  have hFσ : D.gradientSlabData.heightFunction (D.unstableRayPoint p (Real.sqrt w.width) u.1) < D.upperLevel := by
    rw [D.heightFunction_eq_of_mem_unstableSphere p hσ]; have := w.add_width_lt_topLevel; rw [← D.heightFunction_toInterior_eq] at this; exact this
  have hFτ := D.gradientSlabData.heightFunction_flow_crossingTime (D.unstableSphere_subset_orbitsMeetingWindowLevel p w hσ)
  have := D.gradientSlabData.heightFunction_flow_le_heightFunction (x := D.unstableRayPoint p (Real.sqrt w.width) u.1) hlt.le
  linarith

def cocoreCoords (y : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ) : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1)) :=
  WithLp.toLp 2 fun j => y ⟨(j : ℕ) + lam0, by have := j.2; have := D.index_add_succ_eq_finrank; omega⟩

omit p w in
lemma unstableCoordEmbedding_cocoreCoords {y : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ} (hy : MemUnstableSubspace lam0 y) :
    unstableCoordEmbedding lam0 (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank (D.cocoreCoords y) = y := by
  funext i
  by_cases hi : (i : ℕ) < lam0
  · rw [unstableCoordEmbedding_apply_of_lt lam0 (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank _ hi, hy i hi]
  · rw [unstableCoordEmbedding_apply_of_le lam0 (D.unstableSphereDim + 1) D.index_add_succ_eq_finrank _ (not_lt.1 hi)]
    simp only [cocoreCoords, PiLp.toLp_apply]
    congr 1; ext; simp only; omega

omit p w in
lemma norm_cocoreCoords_sq {y : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ} (hy : MemUnstableSubspace lam0 y) :
    ‖D.cocoreCoords y‖ ^ 2 = sumSq y := by
  rw [← D.sumSq_unstableCoordEmbedding, D.unstableCoordEmbedding_cocoreCoords hy]

theorem exists_unstableSphere_eq_of_mem_ascendingPiece {z : ManifoldInterior n C.total} (hz : z ∈ D.ascendingPiece p w.width) (hF : D.gradientSlabData.heightFunction z = D.upperLevel) :
    ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1, ((D.criticalPointBelowLevel p).unstableSphere (D.unstableAdaptedChart p) D.index_add_succ_eq_finrank (D.unstableSphereRadii p) u).1 = z := by
  have hb : D.sphereLevel p w < D.upperLevel := by have := w.add_width_lt_topLevel; rw [← D.heightFunction_toInterior_eq] at this; exact this
  rcases hz with hz | hz
  · exact absurd (D.heightFunction_mem_of_mem_chartCocore p w hz).2 (by rw [hF]; exact not_le.2 hb)
  obtain ⟨σ, hσ, t, ht, rfl⟩ := (D.mem_unstableSphereFlowOut_iff p w).1 hz
  have htt : t = D.gradientSlabData.crossingTime D.upperLevel σ := (D.regularInteriorLevel_upperLevel).time_eq_of_heightFunction_flow_eq hF (D.gradientSlabData.heightFunction_flow_crossingTime (D.unstableSphere_subset_orbitsMeetingWindowLevel p w hσ))
  set y := (D.unstableAdaptedChart p).chart σ with hy
  have hn : ‖D.cocoreCoords y‖ = Real.sqrt w.width := by
    rw [← Real.sqrt_sq (norm_nonneg _), D.norm_cocoreCoords_sq hσ.2.1, hσ.2.2]
  have hε : 0 < Real.sqrt w.width := Real.sqrt_pos.2 w.width_pos
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1 :=
    ⟨(Real.sqrt w.width)⁻¹ • D.cocoreCoords y, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hε.le, hn, inv_mul_cancel₀ hε.ne']⟩
  have hσeq : σ = D.unstableRayPoint p (Real.sqrt w.width) u.1 := by
    show σ = (D.unstableAdaptedChart p).chart.symm _
    rw [show (u.1 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) = (Real.sqrt w.width)⁻¹ • D.cocoreCoords y from rfl, map_smul, smul_smul,
      mul_inv_cancel₀ hε.ne', one_smul, D.unstableCoordEmbedding_cocoreCoords hσ.2.1, (D.unstableAdaptedChart p).chart.left_inv hσ.1]
  refine ⟨u, ?_⟩
  rw [D.criticalPointBelowLevel_unstableSphere_eq_levelProjection p w u, ← hσeq, htt]; rfl

theorem mem_ascendingPiece_iff_exists_unstableSphere {z : ManifoldInterior n C.total} (hF : D.gradientSlabData.heightFunction z = D.upperLevel) :
    z ∈ D.ascendingPiece p w.width ↔ ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1, ((D.criticalPointBelowLevel p).unstableSphere (D.unstableAdaptedChart p) D.index_add_succ_eq_finrank (D.unstableSphereRadii p) u).1 = z :=
  ⟨fun hz => D.exists_unstableSphere_eq_of_mem_ascendingPiece p w hz hF, fun ⟨u, hu⟩ => hu ▸ D.criticalPointBelowLevel_unstableSphere_mem_ascendingPiece p w u⟩

section

variable (q : T.CriticalPointOfIndex (lam0 + 1))

abbrev sphereToLevelSet : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1 → ↥(D.gradientSlabData.heightFunction ⁻¹' {D.upperLevel}) := (D.criticalPointBelowLevel p).unstableSphere (D.unstableAdaptedChart p) D.index_add_succ_eq_finrank (D.unstableSphereRadii p)

abbrev stableSphere : Metric.sphere (0 : EuclideanSpace ℝ (Fin (lam0 + 1))) 1 → ↥(D.gradientSlabData.heightFunction ⁻¹' {D.upperLevel}) := (D.criticalPointAboveLevel q).stableSphere (D.stableAdaptedChart q) D.succ_index_add_eq_finrank (D.stableSphereRadii q)

def sphereCoincidenceSet : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (D.unstableSphereDim + 1))) 1 × Metric.sphere (0 : EuclideanSpace ℝ (Fin (lam0 + 1))) 1) :=
  {c | D.sphereToLevelSet p c.1 = D.stableSphere q c.2}

theorem coincidenceSet_finite : (D.sphereCoincidenceSet p q).Finite :=
  ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.finiteCoincidencesOfTransverse D.unstableSphereDim lam0 n _ _ _ (D.sphereToLevelSet p) (D.stableSphere q) D.unstableSphereDim_add_index_eq
    ((D.criticalPointBelowLevel p).contMDiff_unstableSphere (Ψ := D.unstableAdaptedChart p) D.index_add_succ_eq_finrank (D.unstableSphereRadii p)) ((D.criticalPointAboveLevel q).contMDiff_stableSphere (Ψ' := D.stableAdaptedChart q) D.succ_index_add_eq_finrank (D.stableSphereRadii q)) (D.isTransverse_unstableSphere_stableSphere p q)

def stableSphereIntersection : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (lam0 + 1))) 1) := Prod.snd '' D.sphereCoincidenceSet p q

theorem stableSphereIntersection_finite : (D.stableSphereIntersection p q).Finite := (D.coincidenceSet_finite p q).image _

theorem stableSphereInMiddleSublevel_mem_iff (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (lam0 + 1))) 1) :
    D.stableSphereInMiddleSublevel q x ∈ D.ascendingPieceInSublevel p w ↔ x ∈ D.stableSphereIntersection p q := by
  have hF : D.gradientSlabData.heightFunction (D.stableSphere q x).1 = D.upperLevel := (D.stableSphere q x).2
  constructor
  · rintro ⟨h, hA⟩
    have heq : (⟨(D.stableSphereInMiddleSublevel q x).1, h⟩ : ManifoldInterior n C.total) = (D.stableSphere q x).1 := Subtype.ext rfl
    rw [heq] at hA
    obtain ⟨u, hu⟩ := (D.mem_ascendingPiece_iff_exists_unstableSphere p w hF).1 hA
    exact ⟨(u, x), Subtype.ext hu, rfl⟩
  · rintro ⟨⟨u, x'⟩, hc, rfl⟩
    refine ⟨(D.stableSphere q x').1.2, ?_⟩
    have heq : (⟨(D.stableSphereInMiddleSublevel q x').1, (D.stableSphere q x').1.2⟩ : ManifoldInterior n C.total) = (D.stableSphere q x').1 := Subtype.ext rfl
    rw [heq, D.mem_ascendingPiece_iff_exists_unstableSphere p w hF]
    exact ⟨u, congrArg Subtype.val hc⟩

end

section

open CategoryTheory CategoryTheory.Limits ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology

variable (q : T.CriticalPointOfIndex (lam0 + 1))

instance instFintypeElemStableSphereIntersection : Fintype ↥(D.stableSphereIntersection p q) := (D.stableSphereIntersection_finite p q).fintype

structure IntersectionChartBalls (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (lam0 + 1))) 1) where
  chartBall : ∀ x : ↥(D.stableSphereIntersection p q), BallInChartTarget (chartAt (EuclideanSpace ℝ (Fin lam0)) x₀) x.1
  disjoint_ballPreimage : ∀ i j : ↥(D.stableSphereIntersection p q), i ≠ j → Disjoint (chartBall i).ballPreimage (chartBall j).ballPreimage
  mapsTo_flowBoxInSublevel : ∀ i : ↥(D.stableSphereIntersection p q), ∀ y ∈ (chartBall i).ballPreimage, D.stableSphereInMiddleSublevel q y ∈ D.flowBoxInSublevel p w

instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (lam0 + 1))) = lam0 + 1) := ⟨finrank_euclideanSpace_fin⟩

theorem exists_intersectionChartBalls (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (lam0 + 1))) 1) (hx₀ : ∀ x ∈ D.stableSphereIntersection p q, x ≠ -x₀)
    (ρ : ↥(D.stableSphereIntersection p q) → ℝ) (hρ : ∀ i, 0 < ρ i) :
    ∃ H : D.IntersectionChartBalls p w q x₀, ∀ i, (H.chartBall i).radius ≤ ρ i := by
  classical
  obtain ⟨Uo, hUo, hdisj⟩ := (D.stableSphereIntersection_finite p q).t2_separation
  have hball : ∀ x : ↥(D.stableSphereIntersection p q), ∃ B : BallInChartTarget (chartAt (EuclideanSpace ℝ (Fin lam0)) x₀) x.1,
      B.ballPreimage ⊆ Uo x.1 ∩ D.stableSphereInMiddleSublevel q ⁻¹' D.flowBoxInSublevel p w ∧ B.radius ≤ ρ x := by
    intro x
    set e := chartAt (EuclideanSpace ℝ (Fin lam0)) x₀
    have hxs : x.1 ∈ e.source := by
      rw [show e.source = {-x₀}ᶜ from stereographic'_source (-x₀)]; exact hx₀ x.1 x.2
    have hO : IsOpen (Uo x.1 ∩ D.stableSphereInMiddleSublevel q ⁻¹' D.flowBoxInSublevel p w) := (hUo x.1).2.inter ((D.isOpen_flowBoxInSublevel p w).preimage (D.stableSphereInMiddleSublevel q).continuous)
    have hxO : x.1 ∈ Uo x.1 ∩ D.stableSphereInMiddleSublevel q ⁻¹' D.flowBoxInSublevel p w :=
      ⟨(hUo x.1).1, D.ascendingPieceInSublevel_subset_flowBoxInSublevel p w ((D.stableSphereInMiddleSublevel_mem_iff p w q x.1).2 x.2)⟩
    have hO' : IsOpen (e.target ∩ e.symm ⁻¹' (Uo x.1 ∩ D.stableSphereInMiddleSublevel q ⁻¹' D.flowBoxInSublevel p w)) := e.continuousOn_symm.isOpen_inter_preimage e.open_target hO
    have hxO' : e x.1 ∈ e.target ∩ e.symm ⁻¹' (Uo x.1 ∩ D.stableSphereInMiddleSublevel q ⁻¹' D.flowBoxInSublevel p w) :=
      ⟨e.map_source hxs, by rw [mem_preimage, e.left_inv hxs]; exact hxO⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO' (e x.1) hxO'
    have hsub' : ball (e x.1) (min r (ρ x)) ⊆ e.target ∩ e.symm ⁻¹' (Uo x.1 ∩ D.stableSphereInMiddleSublevel q ⁻¹' D.flowBoxInSublevel p w) :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hsub
    refine ⟨⟨hxs, min r (ρ x), lt_min hr (hρ x), fun v hv => (hsub' hv).1⟩, fun y hy => ?_, min_le_right _ _⟩
    have := (hsub' hy.2).2
    rw [mem_preimage, e.left_inv hy.1] at this
    exact this
  choose B hB using hball
  refine ⟨⟨B, fun i j hij => ?_, fun i y hy => (hB i).1 hy |>.2⟩, fun i => (hB i).2⟩
  have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
  exact Set.disjoint_of_subset (fun y hy => ((hB i).1 hy).1) (fun y hy => ((hB j).1 hy).1) (hdisj i.2 j.2 hne)

variable (Cat : Type*) [Category Cat] [Abelian Cat] [HasCoproducts.{0} Cat] (R : Cat)

lemma stableSphereInMiddleSublevel_mapsTo_compl :
    MapsTo (D.stableSphereInMiddleSublevel q) (FinitePointLocalization.pointSet (Subtype.val : ↥(D.stableSphereIntersection p q) → _))ᶜ (D.ascendingPieceInSublevel p w)ᶜ := fun x hx hA =>
  hx (by rw [FinitePointLocalization.pointSet, Subtype.range_val]; exact (D.stableSphereInMiddleSublevel_mem_iff p w q x).1 hA)

theorem coeff_stableSphere_eq_sum_localContribution {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (lam0 + 1))) 1} (H : D.IntersectionChartBalls p w q x₀)
    (ha : a < T.toFun p.1) (k : ℕ) :
    CategoryStruct.comp (singularHomologyMap Cat R (TopCat.ofHom (D.stableSphereInMiddleSublevel q)) k)
      (CategoryStruct.comp (toRelativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic a))) k)
        (D.coefficient p w Cat R ha k)) =
      ∑ i : ↥(D.stableSphereIntersection p q), CategoryStruct.comp
        (FinitePointLocalization.localContribution Cat R (Subtype.val : ↥(D.stableSphereIntersection p q) → _) (fun i => (H.chartBall i).ballPreimage) (fun i => (H.chartBall i).isOpen_ballPreimage)
          (fun i => (H.chartBall i).mem_ballPreimage) H.disjoint_ballPreimage (D.ascendingPieceInSublevel p w)ᶜ (D.stableSphereInMiddleSublevel q) (D.stableSphereInMiddleSublevel_mapsTo_compl p w q) i k)
        (CategoryStruct.comp (D.flowBoxExcision p w Cat R k).inv (D.flowBoxCoordHomology p w Cat R k)) := by
  classical
  have h1 : CategoryStruct.comp (toRelativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic a))) k)
      (relativeSingularHomologyMap Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (Subtype.val ⁻¹' (T.toFun ⁻¹' Iic a)))
        (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (D.ascendingPieceInSublevel p w)ᶜ)
        (subspaceInclusionOfSubset (X := TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (D.sublevel_subset_compl_ascendingPieceInSublevel p w ha)) (𝟙 _) (by rfl) k) =
      toRelativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (D.ascendingPieceInSublevel p w)ᶜ) k := by
    rw [toRelativeSingularHomology_naturality]
    change singularHomologyMap Cat R (𝟙 _) k ≫ _ = _
    rw [singularHomologyMap_id, Category.id_comp]
  have h2 : CategoryStruct.comp (singularHomologyMap Cat R (TopCat.ofHom (D.stableSphereInMiddleSublevel q)) k) (toRelativeSingularHomology Cat R (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (D.ascendingPieceInSublevel p w)ᶜ) k) =
      CategoryStruct.comp (toRelativeSingularHomology Cat R (subspaceInclusion (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (lam0 + 1))) 1))
        (FinitePointLocalization.pointSet (Subtype.val : ↥(D.stableSphereIntersection p q) → _))ᶜ) k)
        (FinitePointLocalization.inducedMap Cat R (Subtype.val : ↥(D.stableSphereIntersection p q) → _) (D.ascendingPieceInSublevel p w)ᶜ (D.stableSphereInMiddleSublevel q) (D.stableSphereInMiddleSublevel_mapsTo_compl p w q) k) := by
    rw [FinitePointLocalization.inducedMap, relativeSingularHomologyMapOfMapsTo, toRelativeSingularHomology_naturality]; rfl
  rw [← Preadditive.sum_comp, ← FinitePointLocalization.toRelativeSingularHomology_comp_inducedMap_eq_sum, ← h2, ← h1]
  unfold coefficient NondegenerateHeightFunction.CocoreData.coefficientMap
  simp only [Category.assoc]

end

end IndexWindowData

namespace IndexWindowData

open CategoryTheory CategoryTheory.Limits ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

variable {l : ℕ} (D : IndexWindowData T ξ (l + 1)) (p : T.CriticalPointOfIndex (l + 1)) {a : ℝ} (w : D.toDiscFamily.BandWidth a p)
  (q : T.CriticalPointOfIndex (l + 1 + 1)) {x₀ : Sphere l} (H : D.IntersectionChartBalls p w q x₀) (i : ↥(D.stableSphereIntersection p q))

lemma not_mem_stableSphereIntersection_of_mem_ballPreimage {y : Sphere l} (hy : y ∈ (H.chartBall i).ballPreimage) (hyx : y ≠ i.1) : y ∉ D.stableSphereIntersection p q := by
  intro hh
  have hj : (⟨y, hh⟩ : ↥(D.stableSphereIntersection p q)) ≠ i := fun h => hyx (congrArg Subtype.val h)
  exact Set.disjoint_left.1 (H.disjoint_ballPreimage _ _ hj) (H.chartBall ⟨y, hh⟩).mem_ballPreimage hy

def localFlowBoxCoordOnBall : C(↥(ball ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1) (H.chartBall i).radius), EuclideanSpace ℝ (Fin (l + 1))) :=
  ⟨fun v => D.flowBoxCoordInSublevel p w ⟨D.stableSphereInMiddleSublevel q ((H.chartBall i).ballParametrization v), H.mapsTo_flowBoxInSublevel i _ ((H.chartBall i).symm_mem_ballPreimage v)⟩,
    (D.flowBoxCoordInSublevel p w).continuous.comp (((D.stableSphereInMiddleSublevel q).continuous.comp (H.chartBall i).ballParametrization.continuous).subtype_mk _)⟩

lemma localFlowBoxCoordOnBall_mapsTo_puncturedSpace : MapsTo (D.localFlowBoxCoordOnBall p w q H i) {v | v.1 ≠ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1} (puncturedSpace (l + 1)) := by
  intro v hv
  apply D.flowBoxCoordInSublevel_ne_zero p w
  show D.stableSphereInMiddleSublevel q ((H.chartBall i).ballParametrization v) ∈ (D.ascendingPieceInSublevel p w)ᶜ
  rw [mem_compl_iff, D.stableSphereInMiddleSublevel_mem_iff p w q]
  exact D.not_mem_stableSphereIntersection_of_mem_ballPreimage p w q H i ((H.chartBall i).symm_mem_ballPreimage v) ((H.chartBall i).ballParametrization_mapsTo hv)

lemma stableSphereInMiddleSublevel_mem_flowBox_diff (v : ↥({v : ↥(ball ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1) (H.chartBall i).radius) |
      v.1 ≠ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1})) :
    D.stableSphereInMiddleSublevel q ((H.chartBall i).ballParametrization v.1) ∈ (D.ascendingPieceInSublevel p w)ᶜ ∩ D.flowBoxInSublevel p w := by
  rw [mem_inter_iff, mem_compl_iff, D.stableSphereInMiddleSublevel_mem_iff p w q]
  exact ⟨D.not_mem_stableSphereIntersection_of_mem_ballPreimage p w q H i ((H.chartBall i).symm_mem_ballPreimage v.1) ((H.chartBall i).ballParametrization_mapsTo v.2), H.mapsTo_flowBoxInSublevel i _ ((H.chartBall i).symm_mem_ballPreimage v.1)⟩

def localFlowBoxCoordRelHomologyMap (k : ℕ) :
    relativeSingularHomology (ModuleCat.{0} ℤ) intModule (subspaceInclusion (TopCat.of ↥(ball ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1) (H.chartBall i).radius))
      {v | v.1 ≠ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1}) k ⟶
      relativeSingularHomology (ModuleCat.{0} ℤ) intModule (interInclusionRight (X := TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (D.ascendingPieceInSublevel p w)ᶜ (D.flowBoxInSublevel p w)) k :=
  relativeSingularHomologyMap (ModuleCat.{0} ℤ) intModule
    (subspaceInclusion (TopCat.of ↥(ball ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1) (H.chartBall i).radius))
      {v | v.1 ≠ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1})
    (interInclusionRight (X := TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (D.ascendingPieceInSublevel p w)ᶜ (D.flowBoxInSublevel p w))
    (TopCat.ofHom ⟨fun v => ⟨D.stableSphereInMiddleSublevel q ((H.chartBall i).ballParametrization v.1), D.stableSphereInMiddleSublevel_mem_flowBox_diff p w q H i v⟩,
      (((D.stableSphereInMiddleSublevel q).continuous.comp ((H.chartBall i).ballParametrization.continuous.comp continuous_subtype_val))).subtype_mk (D.stableSphereInMiddleSublevel_mem_flowBox_diff p w q H i)⟩)
    (TopCat.ofHom ⟨fun v => ⟨D.stableSphereInMiddleSublevel q ((H.chartBall i).ballParametrization v), H.mapsTo_flowBoxInSublevel i _ ((H.chartBall i).symm_mem_ballPreimage v)⟩,
      ((D.stableSphereInMiddleSublevel q).continuous.comp (H.chartBall i).ballParametrization.continuous).subtype_mk fun v => H.mapsTo_flowBoxInSublevel i _ ((H.chartBall i).symm_mem_ballPreimage v)⟩) (by rfl) k

lemma pairIso_localFlowBoxCoordRelHomologyMap_flowBoxExcision (k : ℕ) :
    CategoryStruct.comp ((H.chartBall i).chartPairIso (ModuleCat.{0} ℤ) intModule k).hom
      (CategoryStruct.comp (D.localFlowBoxCoordRelHomologyMap p w q H i k) (D.flowBoxExcision p w (ModuleCat.{0} ℤ) intModule k).hom) =
      relativeSingularHomologyMap (ModuleCat.{0} ℤ) intModule (interInclusionRight (X := TopCat.of (Sphere l)) ({i.1}ᶜ : Set (Sphere l)) (H.chartBall i).ballPreimage)
        (subspaceInclusion (TopCat.of ↥(T.toFun ⁻¹' Iic D.upperLevel)) (D.ascendingPieceInSublevel p w)ᶜ)
        (TopCat.ofHom ⟨fun y => ⟨D.stableSphereInMiddleSublevel q y.1, D.stableSphereInMiddleSublevel_mapsTo_compl p w q (FinitePointLocalization.mem_compl_pointSet_of_mem_of_ne (Subtype.val : ↥(D.stableSphereIntersection p q) → _)
          (fun i => (H.chartBall i).ballPreimage) (fun i => (H.chartBall i).mem_ballPreimage) H.disjoint_ballPreimage i y.2.2 y.2.1)⟩, ((D.stableSphereInMiddleSublevel q).continuous.comp continuous_subtype_val).subtype_mk _⟩)
        (TopCat.ofHom ((D.stableSphereInMiddleSublevel q).comp ⟨Subtype.val, continuous_subtype_val⟩)) rfl k := by
  rw [BallInChartTarget.chartPairIso, relativeSingularHomologyIsoOfIsIsoPair, relativeSingularHomologyIsoOfHomologyIso_hom, localFlowBoxCoordRelHomologyMap, flowBoxExcision, NondegenerateHeightFunction.CocoreData.flowBoxExcision,
    excisionIso_hom, relativeSingularHomologyMap_comp, relativeSingularHomologyMap_comp]
  · exact relativeSingularHomologyMap_congr _ _ _ _
      (by apply TopCat.ext; intro y; apply Subtype.ext
          show D.stableSphereInMiddleSublevel q ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).symm ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) y.1)) = D.stableSphereInMiddleSublevel q y.1
          rw [(chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).left_inv y.2.2.1])
      (by apply TopCat.ext; intro y
          show D.stableSphereInMiddleSublevel q ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).symm ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) y.1)) = D.stableSphereInMiddleSublevel q y.1
          rw [(chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).left_inv y.2.1]) _ _ k
  all_goals rfl

lemma localFlowBoxCoordRelHomologyMap_comp_flowBoxCoordHomology (k : ℕ) :
    CategoryStruct.comp (D.localFlowBoxCoordRelHomologyMap p w q H i k) (D.flowBoxCoordHomology p w (ModuleCat.{0} ℤ) intModule k) =
      relativeSingularHomologyMapOfMapsTo (ModuleCat.{0} ℤ) intModule (D.localFlowBoxCoordOnBall p w q H i) (D.localFlowBoxCoordOnBall_mapsTo_puncturedSpace p w q H i) k := by
  rw [localFlowBoxCoordRelHomologyMap, flowBoxCoordHomology, NondegenerateHeightFunction.CocoreData.flowBoxCoordHomologyMap, relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp] <;> rfl

theorem sphereGenerator_localContribution_eq :
    CategoryStruct.comp (sphereGenerator (ModuleCat.{0} ℤ) intModule l)
      (CategoryStruct.comp
        (FinitePointLocalization.localContribution (ModuleCat.{0} ℤ) intModule (Subtype.val : ↥(D.stableSphereIntersection p q) → _) (fun i => (H.chartBall i).ballPreimage)
          (fun i => (H.chartBall i).isOpen_ballPreimage) (fun i => (H.chartBall i).mem_ballPreimage) H.disjoint_ballPreimage (D.ascendingPieceInSublevel p w)ᶜ (D.stableSphereInMiddleSublevel q) (D.stableSphereInMiddleSublevel_mapsTo_compl p w q) i (l + 1))
        (CategoryStruct.comp (D.flowBoxExcision p w (ModuleCat.{0} ℤ) intModule (l + 1)).inv (D.flowBoxCoordHomology p w (ModuleCat.{0} ℤ) intModule (l + 1)))) =
      generatorSign (H.chartBall i) • CategoryStruct.comp (localHomologyTopIso (ModuleCat.{0} ℤ) intModule (l + 1)).inv
        (CategoryStruct.comp ((H.chartBall i).translationIso (ModuleCat.{0} ℤ) intModule (l + 1)).inv
          (relativeSingularHomologyMapOfMapsTo (ModuleCat.{0} ℤ) intModule (D.localFlowBoxCoordOnBall p w q H i) (D.localFlowBoxCoordOnBall_mapsTo_puncturedSpace p w q H i) (l + 1))) := by
  rw [FinitePointLocalization.localContribution]
  simp only [Category.assoc]
  have hloc : ∀ {Z : ModuleCat.{0} ℤ} (f : relativeSingularHomology (ModuleCat.{0} ℤ) intModule (subspaceInclusion (TopCat.of (Sphere l)) ({i.1}ᶜ : Set (Sphere l))) (l + 1) ⟶ Z),
      CategoryStruct.comp (sphereGenerator (ModuleCat.{0} ℤ) intModule l)
        (CategoryStruct.comp (toRelativeSingularHomology (ModuleCat.{0} ℤ) intModule (subspaceInclusion (TopCat.of (Sphere l)) ({i.1}ᶜ : Set (Sphere l))) (l + 1)) f) =
      CategoryStruct.comp (localSphereGenerator (ModuleCat.{0} ℤ) intModule l i.1) f := fun f => by rw [← Category.assoc]; rfl
  rw [hloc, localSphereGenerator_eq_generatorSign_smul (H.chartBall i), Preadditive.zsmul_comp, (H.chartBall i).chartClass_eq_comp_ballParametrization (ModuleCat.{0} ℤ) intModule]
  simp only [Category.assoc]
  congr 3
  have hp : CategoryStruct.comp ((H.chartBall i).chartPairIso (ModuleCat.{0} ℤ) intModule (l + 1)).inv ((H.chartBall i).excisionIso (ModuleCat.{0} ℤ) intModule (l + 1)).hom =
      relativeSingularHomologyMapOfMapsTo (ModuleCat.{0} ℤ) intModule (H.chartBall i).ballParametrization (H.chartBall i).ballParametrization_mapsTo (l + 1) :=
    (Iso.inv_comp_eq _).2 ((H.chartBall i).chartPairIso_hom_comp_ballParametrization (ModuleCat.{0} ℤ) intModule (l + 1)).symm
  rw [← hp, Category.assoc]
  erw [Iso.hom_inv_id_assoc]
  rw [← D.pairIso_localFlowBoxCoordRelHomologyMap_flowBoxExcision p w q H i (l + 1)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  exact D.localFlowBoxCoordRelHomologyMap_comp_flowBoxCoordHomology p w q H i (l + 1)

end IndexWindowData

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology

open CategoryTheory CategoryTheory.Limits ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

variable (C : Type*) [Category C] [Abelian C] [HasCoproducts.{0} C] (R : C) {n : ℕ}

def ballTranslateHomologyIso (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    relativeSingularHomology C R (subspaceInclusion (TopCat.of ↥(Metric.ball x r)) {v | v.1 ≠ x}) k ≅ localHomology C R n k :=
  haveI := isIso_relativeHomologyMap_ballTranslateToOrigin C R x hr k
  asIso (relativeSingularHomologyMapOfMapsTo C R (ballTranslateToOrigin x r) (ballTranslateToOrigin_mapsTo_puncturedSpace x r) k)

theorem exists_radius_localDegree_eq_sign_det {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg : ContinuousOn g U)
    {L : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (EuclideanSpace ℝ (Fin n))}
    (hd : HasFDerivAt g (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) x) (hgx : g x = 0) :
    ∃ ρ > 0, ∀ r (hr : 0 < r), r ≤ ρ → Metric.ball x r ⊆ U ∧
      ∃ (hmg : Set.MapsTo (fun v : ↥(Metric.ball x r) => g v.1) {v | v.1 ≠ x} (puncturedSpace n))
        (hcg : Continuous fun v : ↥(Metric.ball x r) => g v.1),
        (ballTranslateHomologyIso C R x hr n).inv ≫ relativeSingularHomologyMapOfMapsTo C R ⟨fun v : ↥(Metric.ball x r) => g v.1, hcg⟩ hmg n =
          (SignType.sign (LinearMap.det (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) : ℤ) • 𝟙 _ := by
  obtain ⟨ρ, hρ, hsub, hmg, hcg, heq⟩ := exists_relativeHomologyMap_eq_sign_det_smul C R hU hx hg hd hgx
  refine ⟨ρ, hρ, fun r hr hrρ => ⟨(Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrρ)).trans hsub, ?_⟩⟩
  let j : C(↥(Metric.ball x r), ↥(Metric.closedBall x ρ)) :=
    ⟨fun v => ⟨v.1, Metric.closedBall_subset_closedBall hrρ (Metric.ball_subset_closedBall v.2)⟩, (continuous_subtype_val.subtype_mk _)⟩
  have hj : Set.MapsTo j {v | v.1 ≠ x} {v | v.1 ≠ x} := fun v hv => hv
  have hmg' : Set.MapsTo (fun v : ↥(Metric.ball x r) => g v.1) {v | v.1 ≠ x} (puncturedSpace n) := fun v hv => hmg (hj hv)
  have hcg' : Continuous fun v : ↥(Metric.ball x r) => g v.1 := hcg.comp j.continuous
  refine ⟨hmg', hcg', ?_⟩
  have h1 : relativeSingularHomologyMapOfMapsTo C R ⟨fun v : ↥(Metric.ball x r) => g v.1, hcg'⟩ hmg' n =
      relativeSingularHomologyMapOfMapsTo C R j hj n ≫ relativeSingularHomologyMapOfMapsTo C R ⟨fun v : ↥(Metric.closedBall x ρ) => g v.1, hcg⟩ hmg n :=
    by rw [← relativeSingularHomologyMapOfMapsTo_comp]; rfl
  have h2 : relativeSingularHomologyMapOfMapsTo C R (ballTranslateToOrigin x r) (ballTranslateToOrigin_mapsTo_puncturedSpace x r) n =
      relativeSingularHomologyMapOfMapsTo C R j hj n ≫ relativeSingularHomologyMapOfMapsTo C R (closedBallSubCenter x ρ) (closedBallSubCenter_mapsTo_puncturedSpace x ρ) n :=
    by rw [← relativeSingularHomologyMapOfMapsTo_comp]; rfl
  rw [h1, heq, Preadditive.comp_zsmul, ← h2, Iso.inv_comp_eq, Preadditive.comp_zsmul, Category.comp_id]
  rfl

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

open ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement NondegenerateHeightFunction

variable {n : ℕ} {C : ManifoldTriad.{0} n} {T : C.NondegenerateHeightFunction} {ξ : C.GradientLikeInteriorVectorField T.toFun}

namespace IndexWindowData

open CategoryTheory CategoryTheory.Limits ClassicalDifferentialTopology.ClassicalTopology.SingularHomology ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ChartLocalHomology ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology

variable {l : ℕ} (D : IndexWindowData T ξ (l + 1)) (p : T.CriticalPointOfIndex (l + 1)) {a : ℝ} (w : D.toDiscFamily.BandWidth a p)
  (q : T.CriticalPointOfIndex (l + 1 + 1)) (x₀ : Sphere l)

def localFlowBoxCoord (v : EuclideanSpace ℝ (Fin (l + 1))) : EuclideanSpace ℝ (Fin (l + 1)) :=
  D.flowBoxCoord p w (D.stableSphere q ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).symm v)).1

def localFlowBoxCoordDomain : Set (EuclideanSpace ℝ (Fin (l + 1))) :=
  (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).target ∩
    (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).symm ⁻¹' ((fun y => (D.stableSphere q y).1) ⁻¹' D.flowBox p w)

lemma continuous_stableSphere_val : Continuous fun y : Sphere l => (D.stableSphere q y).1 :=
  continuous_subtype_val.comp ((D.criticalPointAboveLevel q).contMDiff_stableSphere D.succ_index_add_eq_finrank (D.stableSphereRadii q)).continuous

lemma isOpen_localFlowBoxCoordDomain : IsOpen (D.localFlowBoxCoordDomain p w q x₀) :=
  (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).continuousOn_symm.isOpen_inter_preimage (chartAt _ x₀).open_target
    ((D.isOpen_flowBox p w).preimage (D.continuous_stableSphere_val q))

lemma continuousOn_localFlowBoxCoord : ContinuousOn (D.localFlowBoxCoord p w q x₀) (D.localFlowBoxCoordDomain p w q x₀) :=
  (D.continuousOn_flowBoxCoord p w).comp (((D.continuous_stableSphere_val q).comp_continuousOn (chartAt _ x₀).continuousOn_symm).mono
    inter_subset_left) fun _ hv => hv.2

lemma chartAt_mem_localFlowBoxCoordDomain (i : ↥(D.stableSphereIntersection p q)) (hx₀ : ∀ x ∈ D.stableSphereIntersection p q, x ≠ -x₀) :
    (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1 ∈ D.localFlowBoxCoordDomain p w q x₀ := by
  have hxs : i.1 ∈ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source := by
    rw [show (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source = {-x₀}ᶜ from stereographic'_source (-x₀)]; exact hx₀ i.1 i.2
  refine ⟨(chartAt _ x₀).map_source hxs, ?_⟩
  show (D.stableSphere q ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).symm ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1))).1 ∈ D.flowBox p w
  rw [(chartAt _ x₀).left_inv hxs]
  have hA : (D.stableSphere q i.1).1 ∈ D.ascendingPiece p w.width := (D.mem_ascendingPiece_iff_exists_unstableSphere p w (D.stableSphere q i.1).2).2 (by
    obtain ⟨⟨u, x⟩, hc, hx⟩ := i.2; exact ⟨u, by rw [← hx]; exact congrArg Subtype.val hc⟩)
  exact D.ascendingPiece_subset_flowBox p w hA

lemma localFlowBoxCoord_chartAt_eq_zero (i : ↥(D.stableSphereIntersection p q)) (hx₀ : ∀ x ∈ D.stableSphereIntersection p q, x ≠ -x₀) :
    D.localFlowBoxCoord p w q x₀ ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1) = 0 := by
  have hxs : i.1 ∈ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source := by
    rw [show (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀).source = {-x₀}ᶜ from stereographic'_source (-x₀)]; exact hx₀ i.1 i.2
  unfold localFlowBoxCoord
  rw [(chartAt _ x₀).left_inv hxs]
  have hA : (D.stableSphere q i.1).1 ∈ D.ascendingPiece p w.width := (D.mem_ascendingPiece_iff_exists_unstableSphere p w (D.stableSphere q i.1).2).2 (by
    obtain ⟨⟨u, x⟩, hc, hx⟩ := i.2; exact ⟨u, by rw [← hx]; exact congrArg Subtype.val hc⟩)
  exact (D.flowBoxCoord_eq_zero_iff p w (D.ascendingPiece_subset_flowBox p w hA) (le_of_eq (D.stableSphere q i.1).2)).2 hA

theorem exists_radius_localFlowBoxCoord_degree_eq_sign_det (i : ↥(D.stableSphereIntersection p q)) (hx₀ : ∀ x ∈ D.stableSphereIntersection p q, x ≠ -x₀)
    {L : EuclideanSpace ℝ (Fin (l + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (l + 1))}
    (hd : HasFDerivAt (D.localFlowBoxCoord p w q x₀) (L : EuclideanSpace ℝ (Fin (l + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (l + 1)))
      ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1)) :
    ∃ ρ > 0, ∀ r (hr : 0 < r), r ≤ ρ → Metric.ball ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1) r ⊆ D.localFlowBoxCoordDomain p w q x₀ ∧
      ∃ (hmg : Set.MapsTo (fun v : ↥(Metric.ball ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1) r) => D.localFlowBoxCoord p w q x₀ v.1)
          {v | v.1 ≠ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1} (puncturedSpace (l + 1)))
        (hcg : Continuous fun v : ↥(Metric.ball ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1) r) => D.localFlowBoxCoord p w q x₀ v.1),
        (ballTranslateHomologyIso (ModuleCat.{0} ℤ) intModule _ hr (l + 1)).inv ≫ relativeSingularHomologyMapOfMapsTo (ModuleCat.{0} ℤ) intModule ⟨_, hcg⟩ hmg (l + 1) =
          (SignType.sign (LinearMap.det (L : EuclideanSpace ℝ (Fin (l + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (l + 1)))) : ℤ) • 𝟙 _ :=
  exists_radius_localDegree_eq_sign_det (ModuleCat.{0} ℤ) intModule (D.isOpen_localFlowBoxCoordDomain p w q x₀) (D.chartAt_mem_localFlowBoxCoordDomain p w q x₀ i hx₀) (D.continuousOn_localFlowBoxCoord p w q x₀)
    hd (D.localFlowBoxCoord_chartAt_eq_zero p w q x₀ i hx₀)

variable {x₀} (H : D.IntersectionChartBalls p w q x₀) (i : ↥(D.stableSphereIntersection p q))

lemma localFlowBoxCoordOnBall_apply (v : ↥(ball ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1) (H.chartBall i).radius)) :
    D.localFlowBoxCoordOnBall p w q H i v = D.localFlowBoxCoord p w q x₀ v.1 := rfl

theorem sphereGenerator_localContribution_eq_sign_mul {L : EuclideanSpace ℝ (Fin (l + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (l + 1))} {ρ : ℝ}
    (hρ : ∀ r (hr : 0 < r), r ≤ ρ → Metric.ball ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1) r ⊆ D.localFlowBoxCoordDomain p w q x₀ ∧
      ∃ (hmg : Set.MapsTo (fun v : ↥(Metric.ball ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1) r) => D.localFlowBoxCoord p w q x₀ v.1)
          {v | v.1 ≠ (chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1} (puncturedSpace (l + 1)))
        (hcg : Continuous fun v : ↥(Metric.ball ((chartAt (EuclideanSpace ℝ (Fin (l + 1))) x₀) i.1) r) => D.localFlowBoxCoord p w q x₀ v.1),
        (ballTranslateHomologyIso (ModuleCat.{0} ℤ) intModule _ hr (l + 1)).inv ≫ relativeSingularHomologyMapOfMapsTo (ModuleCat.{0} ℤ) intModule ⟨_, hcg⟩ hmg (l + 1) =
          (SignType.sign (LinearMap.det (L : EuclideanSpace ℝ (Fin (l + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (l + 1)))) : ℤ) • 𝟙 _)
    (hr : (H.chartBall i).radius ≤ ρ) :
    CategoryStruct.comp (sphereGenerator (ModuleCat.{0} ℤ) intModule l)
      (CategoryStruct.comp
        (FinitePointLocalization.localContribution (ModuleCat.{0} ℤ) intModule (Subtype.val : ↥(D.stableSphereIntersection p q) → _) (fun i => (H.chartBall i).ballPreimage)
          (fun i => (H.chartBall i).isOpen_ballPreimage) (fun i => (H.chartBall i).mem_ballPreimage) H.disjoint_ballPreimage (D.ascendingPieceInSublevel p w)ᶜ (D.stableSphereInMiddleSublevel q) (D.stableSphereInMiddleSublevel_mapsTo_compl p w q) i (l + 1))
        (CategoryStruct.comp (D.flowBoxExcision p w (ModuleCat.{0} ℤ) intModule (l + 1)).inv (D.flowBoxCoordHomology p w (ModuleCat.{0} ℤ) intModule (l + 1)))) =
      (generatorSign (H.chartBall i) * (SignType.sign (LinearMap.det (L : EuclideanSpace ℝ (Fin (l + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (l + 1)))) : ℤ)) •
        (localHomologyTopIso (ModuleCat.{0} ℤ) intModule (l + 1)).inv := by
  rw [D.sphereGenerator_localContribution_eq p w q H i, mul_smul]
  congr 1
  obtain ⟨-, hmg, hcg, heq⟩ := hρ (H.chartBall i).radius (H.chartBall i).radius_pos hr
  have htr : ((H.chartBall i).translationIso (ModuleCat.{0} ℤ) intModule (l + 1)) = ballTranslateHomologyIso (ModuleCat.{0} ℤ) intModule _ (H.chartBall i).radius_pos (l + 1) := rfl
  have hg : relativeSingularHomologyMapOfMapsTo (ModuleCat.{0} ℤ) intModule (D.localFlowBoxCoordOnBall p w q H i) (D.localFlowBoxCoordOnBall_mapsTo_puncturedSpace p w q H i) (l + 1) =
      relativeSingularHomologyMapOfMapsTo (ModuleCat.{0} ℤ) intModule ⟨_, hcg⟩ hmg (l + 1) := rfl
  rw [htr, hg, heq, Preadditive.comp_zsmul, Category.comp_id]

end IndexWindowData

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad
