import MonopoleEquations.ThinTubeGluing.TubeFieldFamilies
import MonopoleEquations.BubblingCompactness.ConvergenceHypothesesLocalAnalysis
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ConnectionsAndCurvature.MetricConnectionSmoothness
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace LimitDefectDensityBounds

theorem continuous_doubletFirstDefect (t₀ t' : ℝ) : Continuous (doubletFirstDefect t₀ t') := by
  unfold doubletFirstDefect doubletFirstSumOfSquares normSqSum bifundamentalRowNormSq bifundamentalRowInner vectorEntriesSqSum bifundamentalCrossInner bifundamentalRightMomentCircle bifundamentalMomentCircle doubletMomentCircle
  fun_prop

theorem doubletCouplings_nonneg (a : GaugeFactor 2 2) : 0 ≤ doubletCouplings 1 3 a := by
  rcases a with i | i <;> fin_cases i <;> simp [doubletCouplings]

theorem doubletFirstDefect_nonneg (v : MatterSpace) : 0 ≤ doubletFirstDefect 1 3 v := (MonopoleEquations.QuaternionicRepresentationFacts.doubletFirstMomentNormSqDecomp 1 3 v).2 le_rfl (by norm_num)

abbrev matterProjection : FieldSpace →L[ℝ] MatterSpace := orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) MatterSpace
abbrev connectionComponent (i : Fin 4) : FieldSpace →L[ℝ] InfinitesimalGaugeAlgebra 2 2 := (piLpProj (InfinitesimalGaugeAlgebra 2 2) i).comp (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra 2 2)) MatterSpace)

def defectDensityOfJet (e : Frame) (x : RealFourSpace) (v : FieldSpace) (D : RealFourSpace →L[ℝ] FieldSpace) : ℝ :=
  ‖(WithLp.toLp 2 fun i => matterProjection (D (e.basisVector i x)) + (bifundamentalDoubletFirstRep.quaternionMul (e.selfDualConnectionForm x i) + bifundamentalDoubletFirstRep.infinitesimalAction (connectionComponent i v)) (matterProjection v) : CotangentTensor MatterSpace)‖ ^ 2 +
  ‖antiSelfDualComponents (InfinitesimalGaugeAlgebra 2 2) (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j =>
      connectionComponent j (D (e.basisVector i x)) - connectionComponent i (D (e.basisVector j x)) + InfinitesimalGaugeAlgebra.bracket (connectionComponent i v) (connectionComponent j v) -
      ∑ k, e.structureCoeff i j k x • connectionComponent k v : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra 2 2)))‖ ^ 2 +
  doubletFirstDefect 1 3 (matterProjection v) + (‖matterProjection v‖ ^ 2 - 3) ^ 2

theorem defectDensity_eq_defectDensityOfJet (e : Frame) (c : RealFourSpace → FieldSpace) (x : RealFourSpace) (hc : DifferentiableAt ℝ c x) :
    frameDefectDensity e c x = defectDensityOfJet e x (c x) (fderiv ℝ c x) := by
  have h1 : fderiv ℝ (spinorPart c) x = matterProjection.comp (fderiv ℝ c x) :=
    (matterProjection.hasFDerivAt.comp x hc.hasFDerivAt).fderiv
  have h2 : ∀ j, fderiv ℝ (fun y => (c y).fst j) x = (connectionComponent j).comp (fderiv ℝ c x) :=
    fun j => ((connectionComponent j).hasFDerivAt.comp x hc.hasFDerivAt).fderiv
  simp only [frameDefectDensity, defectDensityOfJet, antiSelfDualFieldStrength, fieldStrength, potentialPart, covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, h1, h2]
  rfl

theorem continuous_defectDensityOfJet (e : Frame) (he : e.IsSmoothOn univ) :
    Continuous fun p : RealFourSpace × FieldSpace × (RealFourSpace →L[ℝ] FieldSpace) => defectDensityOfJet e p.1 p.2.1 p.2.2 := by
  have hv : ∀ i, Continuous (e.basisVector i) := fun i => continuousOn_univ.mp (he.contDiffOn_basisVector i).continuousOn
  have hs : ∀ i, Continuous fun x => e.selfDualConnectionForm x i := fun i =>
    (continuous_apply i).comp (continuousOn_univ.mp he.contDiffOn_selfDualConnectionForm.continuousOn)
  have hc : ∀ i j k, Continuous (e.structureCoeff i j k) := fun i j k => continuousOn_univ.mp (he.contDiffOn_structureCoeff i j k).continuousOn
  have hq := continuous_doubletFirstDefect 1 3
  unfold defectDensityOfJet
  fun_prop

theorem defectDensity_nonneg (e : Frame) (c : RealFourSpace → FieldSpace) (x : RealFourSpace) : 0 ≤ frameDefectDensity e c x := by
  unfold frameDefectDensity
  have := doubletFirstDefect_nonneg (c x).snd
  have h1 := sq_nonneg ‖covariantDeriv e (bifundamentalDoubletFirstRep.positiveSpinorConnection e (potentialPart c)) (spinorPart c) x‖
  have h2 := sq_nonneg ‖antiSelfDualFieldStrength e (potentialPart c) x‖
  have h3 := sq_nonneg (‖(c x).snd‖ ^ 2 - 3)
  linarith

theorem defectDensity_branchedCoverMetric_nonneg (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) : 0 ≤ planarDefectDensity 1 3 m c z := by
  unfold planarDefectDensity
  have := doubletFirstDefect_nonneg (c z).snd
  have h1 := sq_nonneg ‖covariantDeriv m.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential c)) (liftedSpinor c) (complexEmbedding z)‖
  have h3 := sq_nonneg (‖(c z).snd‖ ^ 2 + 3 / 4 * m.scalarCurvature z)
  have h2 : 0 ≤ couplingWeightedNormSq (doubletCouplings 1 3) (antiSelfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z)) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun α _ => div_nonneg (sq_nonneg _) (doubletCouplings_nonneg _)
  linarith

theorem eventually_abs_defectDensity_sub_lt_of_tendstoUniformlyOn (e : Frame) (he : e.IsSmoothOn univ) {ι : Type} (l : Filter ι) (f : ι → RealFourSpace → FieldSpace)
    (g : RealFourSpace → FieldSpace) (hg : ContDiff ℝ ∞ g) (K : Set RealFourSpace) (hK : IsCompact K)
    (h0 : TendstoUniformlyOn f g l K) (h1 : TendstoUniformlyOn (fun n => fderiv ℝ (f n)) (fderiv ℝ g) l K)
    (hd : ∀ᶠ n in l, ∀ x ∈ K, DifferentiableAt ℝ (f n) x) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ x ∈ K, |frameDefectDensity e (f n) x - frameDefectDensity e g x| < ε := by
  intro ε hε
  have hgc : Continuous g := hg.continuous
  have hgd : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn hgc.continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn hgd.continuousOn
  set M := max M₁ M₂ with hM
  set S : Set (RealFourSpace × FieldSpace × (RealFourSpace →L[ℝ] FieldSpace)) := K ×ˢ (closedBall 0 (M + 1) ×ˢ closedBall 0 (M + 1))
  have hS : IsCompact S := hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hu := hS.uniformContinuousOn_of_continuous (continuous_defectDensityOfJet e he).continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  have e0 := Metric.tendstoUniformlyOn_iff.mp h0 (min δ 1) (lt_min hδ one_pos)
  have e1 := Metric.tendstoUniformlyOn_iff.mp h1 (min δ 1) (lt_min hδ one_pos)
  filter_upwards [e0, e1, hd] with n hn0 hn1 hnd x hx
  have a0 := hn0 x hx
  have a1 := hn1 x hx
  have b0 : ‖g x‖ ≤ M := (hM₁ x hx).trans (le_max_left _ _)
  have b1 : ‖fderiv ℝ g x‖ ≤ M := (hM₂ x hx).trans (le_max_right _ _)
  have c0 : ‖f n x‖ ≤ M + 1 := by
    have := norm_le_norm_add_norm_sub' (f n x) (g x)
    rw [dist_eq_norm, ← norm_neg, neg_sub] at a0
    linarith [min_le_right δ 1]
  have c1 : ‖fderiv ℝ (f n) x‖ ≤ M + 1 := by
    have := norm_le_norm_add_norm_sub' (fderiv ℝ (f n) x) (fderiv ℝ g x)
    rw [dist_eq_norm, ← norm_neg, neg_sub] at a1
    linarith [min_le_right δ 1]
  have hp : (x, f n x, fderiv ℝ (f n) x) ∈ S :=
    ⟨hx, mem_closedBall_zero_iff.mpr c0, mem_closedBall_zero_iff.mpr c1⟩
  have hq : (x, g x, fderiv ℝ g x) ∈ S :=
    ⟨hx, mem_closedBall_zero_iff.mpr (by linarith), mem_closedBall_zero_iff.mpr (by linarith)⟩
  have hdist : dist (x, f n x, fderiv ℝ (f n) x) (x, g x, fderiv ℝ g x) < δ := by
    simp only [Prod.dist_eq, dist_self]
    refine max_lt hδ (max_lt ?_ ?_)
    · rw [dist_comm]; exact lt_of_lt_of_le a0 (min_le_left _ _)
    · rw [dist_comm]; exact lt_of_lt_of_le a1 (min_le_left _ _)
  have := hδ' _ hp _ hq hdist
  rw [defectDensity_eq_defectDensityOfJet e _ x (hnd x hx), defectDensity_eq_defectDensityOfJet e g x (hg.differentiable (by simp) x), ← Real.dist_eq]
  exact this

end LimitDefectDensityBounds
end MonopoleEquations
