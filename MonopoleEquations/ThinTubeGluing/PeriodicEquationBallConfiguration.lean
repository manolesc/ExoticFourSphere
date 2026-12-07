import MonopoleEquations.ThinTubeGluing.TubeFieldFamilies
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace PeriodicEquationJetBounds

def uncurriedEquation (N : RealFourSpace → MatterSpace → EquationSpace) : RealFourSpace × MatterSpace → EquationSpace := fun p => N p.1 p.2
def gaugeEquationComponent (N : RealFourSpace → MatterSpace → EquationSpace) (a : Fin 3) : RealFourSpace × MatterSpace → GaugeAlgebra := fun p => (N p.1 p.2).fst a
def matterEquationComponent (N : RealFourSpace → MatterSpace → EquationSpace) : RealFourSpace × MatterSpace → MatterSpace := fun p => (N p.1 p.2).snd
def ballLocalConfiguration (x : RealFourSpace) (r : ℝ) (c : RealFourSpace → FieldSpace) : LocalConfiguration 2 2 MatterSpace := ⟨ball x r, branchedCoverMetric.orthonormalFrame, potentialPart c, spinorPart c⟩
def sqMaxOneAddOne (J : ℝ) : ℝ := (max 1 J + 1) ^ 2

theorem norm_sq_eq_norm_complexCoord_sq_add_sq (y : RealFourSpace) : ‖y‖ ^ 2 = ‖planeComplexCoord y‖ ^ 2 + y 1 ^ 2 + y 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.normSq_apply, Fin.sum_univ_four]
  simp only [planeComplexCoord, Real.norm_eq_abs, sq_abs]; ring

theorem norm_complexCoord_le (y : RealFourSpace) : ‖planeComplexCoord y‖ ≤ ‖y‖ := by
  have h := norm_sq_eq_norm_complexCoord_sq_add_sq y
  have h1 : ‖planeComplexCoord y‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 3)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

theorem abs_apply_le_norm (y : RealFourSpace) (i : Fin 4) : |y i| ≤ ‖y‖ := by
  have := PiLp.norm_apply_le y i
  rwa [Real.norm_eq_abs] at this

theorem complexCoord_sub (x y : RealFourSpace) : planeComplexCoord (y - x) = planeComplexCoord y - planeComplexCoord x := by
  apply Complex.ext <;> simp [planeComplexCoord]

theorem threeHalvesRadius_eq_rpow_and_ofCoords_complexCoord [Fact CoverCoordinateDeckProperties] (x : RealFourSpace) : threeHalvesRadius x = ‖planeComplexCoord x‖ ^ (3 / 2 : ℝ) ∧ 0 ≤ threeHalvesRadius x ∧ ofCoords (planeComplexCoord x) (x 1) (x 3) = x :=
  (Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.1 x

theorem norm_complexCoord_le_max_of_threeHalvesRadius_le [Fact CoverCoordinateDeckProperties] {T : ℝ} {y : RealFourSpace} (hy : threeHalvesRadius y ≤ T) : ‖planeComplexCoord y‖ ≤ max 1 T := by
  by_cases h : ‖planeComplexCoord y‖ ≤ 1
  · exact h.trans (le_max_left _ _)
  · push Not at h
    have h1 : ‖planeComplexCoord y‖ ^ (1 : ℝ) ≤ ‖planeComplexCoord y‖ ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h.le (by norm_num)
    rw [Real.rpow_one, ← (threeHalvesRadius_eq_rpow_and_ofCoords_complexCoord y).1] at h1
    exact (h1.trans hy).trans (le_max_right _ _)

theorem threeHalvesRadius_lt_sqMaxOneAddOne_of_mem_ball [Fact CoverCoordinateDeckProperties] {J : ℝ} {x y : RealFourSpace} (hx : threeHalvesRadius x < J) (hy : y ∈ ball x 1) : threeHalvesRadius y < sqMaxOneAddOne J := by
  have h1 := norm_complexCoord_le_max_of_threeHalvesRadius_le hx.le
  have h2 : ‖planeComplexCoord y - planeComplexCoord x‖ < 1 := by
    rw [← complexCoord_sub]; exact (norm_complexCoord_le _).trans_lt (by rwa [mem_ball, dist_eq_norm] at hy)
  have h3 : ‖planeComplexCoord y‖ < max 1 J + 1 := by
    have := norm_sub_norm_le (planeComplexCoord y) (planeComplexCoord x); linarith
  have h4 : (1 : ℝ) ≤ max 1 J + 1 := by have := le_max_left 1 J; linarith
  rw [(threeHalvesRadius_eq_rpow_and_ofCoords_complexCoord y).1, sqMaxOneAddOne]
  calc ‖planeComplexCoord y‖ ^ (3 / 2 : ℝ) < (max 1 J + 1) ^ (3 / 2 : ℝ) :=
        Real.rpow_lt_rpow (norm_nonneg _) h3 (by norm_num)
    _ ≤ (max 1 J + 1) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h4 (by norm_num)
    _ = (max 1 J + 1) ^ 2 := Real.rpow_two _

theorem branchedCoverMetric_orthonormalFrame_isSmoothOn [Fact CoverCoordinateDeckProperties] : branchedCoverMetric.orthonormalFrame.IsSmoothOn univ := (Fact.out : CoverCoordinateDeckProperties).1

theorem deckLattice_properties [Fact CoverCoordinateDeckProperties] (L : DeckLattice) : 0 < L.area ∧ 0 < L.mesh ∧ (∀ x, L.deckTransform 0 0 x = x) ∧
    (∀ a b a' b' x, L.deckTransform a b (L.deckTransform a' b' x) = L.deckTransform (a + a') (b + b') x) ∧
    (∀ a b x, threeHalvesRadius (L.deckTransform a b x) = threeHalvesRadius x ∧ branchedCoverMetric.volumeDensity (planeComplexCoord (L.deckTransform a b x)) = branchedCoverMetric.volumeDensity (planeComplexCoord x)) ∧
    (∀ a b, ContDiff ℝ ∞ (L.deckTransform a b) ∧ MeasurePreserving (L.deckTransform a b) volume volume ∧ Isometry (L.deckTransform a b)) ∧
    (∀ x, L.deckTransform 3 0 x = ofCoords (planeComplexCoord x) (x 1 + 3 * L.screwShift) (x 3)) ∧
    (∀ x, ∃! p : ℤ × ℤ, L.deckTransform p.1 p.2 x ∈ L.fundamentalCell) ∧ MeasurableSet L.fundamentalCell ∧
    ∀ x ∈ L.fundamentalCell, |x 1| ≤ L.mesh ∧ |x 3| ≤ L.mesh :=
  (Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 L

theorem complexCoord_add (y v : RealFourSpace) : planeComplexCoord (y + v) = planeComplexCoord y + planeComplexCoord v := by
  apply Complex.ext <;> simp [planeComplexCoord]

theorem complexCoord_complexEmbedding (u : ℂ) : planeComplexCoord (complexEmbedding u) = u := by
  apply Complex.ext <;> simp [planeComplexCoord, complexEmbedding]

theorem orthonormalFrame_add_of_complexCoord_eq_zero (y v : RealFourSpace) (hv : planeComplexCoord v = 0) : branchedCoverMetric.orthonormalFrame (y + v) = branchedCoverMetric.orthonormalFrame y := by
  simp only [WarpedMetric.orthonormalFrame, complexCoord_add, hv, add_zero]

theorem exists_frameBoundedOn_tube [Fact CoverCoordinateDeckProperties] (k : ℕ) (J : ℝ) : ∃ C, 1 ≤ C ∧ FrameBoundedOn branchedCoverMetric.orthonormalFrame (tube J) k C := by
  have hsm := branchedCoverMetric_orthonormalFrame_isSmoothOn
  have hcd : ContDiff ℝ ∞ branchedCoverMetric.orthonormalFrame := contDiffOn_univ.1 hsm.contDiffOn
  have hco : Continuous branchedCoverMetric.orthonormalFrame.coframe := (contDiffOn_univ.1 hsm.contDiffOn_coframe).continuous
  have hpt : Continuous fun p : ℂ × ℝ × ℝ => ofCoords p.1 p.2.1 p.2.2 :=
    (Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.1.continuous
  have hl : Continuous complexEmbedding := by
    have : complexEmbedding = fun u => ofCoords u 0 0 := funext fun u => ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.1 u).symm
    rw [this]
    exact hpt.comp (Continuous.prodMk continuous_id continuous_const :
      Continuous fun u : ℂ => (u, ((0 : ℝ), (0 : ℝ))))
  have hK : IsCompact (complexEmbedding '' closedBall (0 : ℂ) (max 1 J)) := (isCompact_closedBall _ _).image hl
  have hf : Continuous fun y => ‖branchedCoverMetric.orthonormalFrame.coframe y‖ + ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j branchedCoverMetric.orthonormalFrame y‖ :=
    hco.norm.add (continuous_finsetSum _ fun j _ =>
      (hcd.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm)
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 1 C0, le_max_left _ _, fun x hx => ?_⟩
  set x₀ := complexEmbedding (planeComplexCoord x) with hx₀
  have hv : planeComplexCoord (x - x₀) = 0 := by rw [complexCoord_sub, hx₀, complexCoord_complexEmbedding, sub_self]
  have hxe : x = x₀ + (x - x₀) := by abel
  have hmem : x₀ ∈ complexEmbedding '' closedBall (0 : ℂ) (max 1 J) :=
    ⟨planeComplexCoord x, by rw [mem_closedBall, dist_zero_right]; exact norm_complexCoord_le_max_of_threeHalvesRadius_le (le_of_lt hx), rfl⟩
  have hb := hC0 x₀ hmem
  have hnn : 0 ≤ ‖branchedCoverMetric.orthonormalFrame.coframe x₀‖ + ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j branchedCoverMetric.orthonormalFrame x₀‖ :=
    add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  rw [Real.norm_of_nonneg hnn] at hb
  have hco_eq : branchedCoverMetric.orthonormalFrame.coframe x = branchedCoverMetric.orthonormalFrame.coframe x₀ := by
    simp only [Frame.coframe]; rw [hxe, orthonormalFrame_add_of_complexCoord_eq_zero _ _ hv]
  have hder : ∀ j, iteratedFDeriv ℝ j branchedCoverMetric.orthonormalFrame x = iteratedFDeriv ℝ j branchedCoverMetric.orthonormalFrame x₀ := by
    intro j
    have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := branchedCoverMetric.orthonormalFrame) j (x - x₀) x₀
    have h2 : (fun z => branchedCoverMetric.orthonormalFrame (z + (x - x₀))) = branchedCoverMetric.orthonormalFrame := funext fun z => orthonormalFrame_add_of_complexCoord_eq_zero z _ hv
    rw [h2, ← hxe] at h1; exact h1.symm
  have hs0 : 0 ≤ ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j branchedCoverMetric.orthonormalFrame x₀‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hm := le_max_right 1 C0
  refine ⟨?_, fun j hj => ?_⟩
  · rw [hco_eq]; linarith
  · rw [hder]
    have := Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j branchedCoverMetric.orthonormalFrame x₀‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega : j < k + 1))
    have := norm_nonneg (branchedCoverMetric.orthonormalFrame.coframe x₀)
    linarith

end PeriodicEquationJetBounds
end MonopoleEquations
