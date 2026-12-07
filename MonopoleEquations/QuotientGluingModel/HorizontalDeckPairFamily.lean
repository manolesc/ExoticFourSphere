import MonopoleEquations.QuotientGluingModel.HorizontalDeckTubeChartBounds
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace HorizontalDeckPairFamily
open BubbleGluing

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

def partnerParam (g : GluingData) (q : ℝ × ℝ) : ℝ := areaCoordInv g (-g.areaCoord q.1 - g.twists.angularTwist q.2)

def firstPoint (x : ℂ × ℝ × ℝ) : ComplexTwoSpace := (x.1, exp (x.2.1 + x.2.2 * I))

def partnerPoint (g : GluingData) (x : ℂ × ℝ × ℝ) : ComplexTwoSpace :=
  (exp (-π * (g.twists.areaTwist (g.areaCoord (partnerParam g x.2)) - g.twists.areaTwist (g.areaCoord x.2.1) : ℝ) * I) / conj x.1,
    exp (partnerParam g x.2 + x.2.2 * I))

def pairWithAngle (g : GluingData) (x : ℂ × ℝ × ℝ) : ComplexTwoSpace × ComplexTwoSpace × ℝ :=
  (g.normalizedTubeChart .horizontalDeck (firstPoint x), g.normalizedTubeChart .horizontalDeck (partnerPoint g x),
    arg ((g.normalizedTubeChart .horizontalDeck (partnerPoint g x)).1 / (g.normalizedTubeChart .horizontalDeck (firstPoint x)).1))

def AdmissibleParams (M : QuotientModel g C X) (x : ℂ × ℝ × ℝ) : Prop :=
  ‖x.1‖ = 1 ∧ -g.twists.angularTwist x.2.2 / 2 < g.areaCoord x.2.1 ∧ g.areaCoord x.2.1 ≤ 1 / 2 ∧
  g.areaCoord x.2.1 ≤ 1 / 2 - g.twists.angularTwist x.2.2 ∧ (x.1, exp (x.2.1 + x.2.2 * I)) ∈ g.normalizedTubeDomain .horizontalDeck ∧
  g.normalizedTubeChart .horizontalDeck (x.1, exp (x.2.1 + x.2.2 * I)) ∈ M.offFixedPieceAwayFromCorners

lemma areaCoord_partnerParam (q : ℝ × ℝ) : g.areaCoord (partnerParam g q) = -g.areaCoord q.1 - g.twists.angularTwist q.2 := areaCoord_areaCoordInv g _

lemma nonneg_div_heightUnit_add_iff (hL : 0 < g.depth) (a c : ℝ) : 0 ≤ a / g.heightUnit + c ↔ -c * g.heightUnit ≤ a := by
  have hr0 : 0 < g.heightUnit := by unfold GluingData.heightUnit; linarith
  rw [← le_div_iff₀ hr0]; constructor <;> intro h <;> linarith

lemma forall_cutLevel_le_neighborOffset_iff (hL : 0 < g.depth) (s θ : ℝ) :
    (∀ j : Fin 3, cutLevel .horizontalDeck j ≤ g.neighborOffset .horizontalDeck j (exp (s + θ * I))) ↔
      (-g.depth / 2 ≤ s ∧ s ≤ g.depth / 2 ∧ 0 ≤ shiftedThirdNeighborOffset g s θ) := by
  have e0 : g.neighborOffset .horizontalDeck 0 (exp (s + θ * I)) = logNorm (exp (s + θ * I)) / g.heightUnit + 500 := rfl
  have e1 : g.neighborOffset .horizontalDeck 1 (exp (s + θ * I)) = -(logNorm (exp (s + θ * I))) / g.heightUnit + 500 := by
    show 500 - logNorm (exp (s + θ * I)) / g.heightUnit = _; ring
  have e2' : g.neighborOffset .horizontalDeck 2 (exp (s + θ * I)) = logNorm (localCoordAtOne (exp (s + θ * I))) / g.heightUnit + 1000 := rfl
  have hlo : ∀ j : Fin 3, cutLevel .horizontalDeck j = 0 := by intro j; fin_cases j <;> rfl
  have hr : g.heightUnit = g.depth / 1000 := rfl
  rw [LocalCoordAtOneNorm.logNorm_exp] at e0 e1
  constructor
  · intro h
    have a := h 0; have b := h 1; have c := h 2
    rw [hlo, e0, nonneg_div_heightUnit_add_iff hL, hr] at a
    rw [hlo, e1, nonneg_div_heightUnit_add_iff hL, hr] at b
    rw [hlo, e2', nonneg_div_heightUnit_add_iff hL, hr] at c
    unfold shiftedThirdNeighborOffset
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, c⟩ j
    unfold shiftedThirdNeighborOffset at c
    rw [hlo]
    fin_cases j
    · show 0 ≤ g.neighborOffset .horizontalDeck 0 _; rw [e0, nonneg_div_heightUnit_add_iff hL, hr]; linarith
    · show 0 ≤ g.neighborOffset .horizontalDeck 1 _; rw [e1, nonneg_div_heightUnit_add_iff hL, hr]; linarith
    · show 0 ≤ g.neighborOffset .horizontalDeck 2 _; rw [e2', nonneg_div_heightUnit_add_iff hL, hr]; linarith

lemma areaCoord_neg_half_depth : g.areaCoord (-(g.depth / 2)) = -(1 / 2) := by rw [g.areaCoord_neg, areaCoord_depth_div_two]

lemma mem_Icc_depth_of_areaCoord_mem_Icc {s : ℝ} (h1 : -(1 / 2) ≤ g.areaCoord s) (h2 : g.areaCoord s ≤ 1 / 2) :
    -g.depth / 2 ≤ s ∧ s ≤ g.depth / 2 := by
  constructor
  · have : -(g.depth / 2) ≤ s := (areaCoord_le_areaCoord_iff g).mp (by rw [areaCoord_neg_half_depth]; exact h1)
    linarith
  · exact (areaCoord_le_areaCoord_iff g).mp (by rw [areaCoord_depth_div_two]; exact h2)

lemma mem_middlePieceAwayFromCorners_iff (hg : g.IsAdmissible) (hMem : TubeCoordMembership) (hL : 0 < g.depth) {N : ℂ} (hN : ‖N‖ = 1) {s θ : ℝ}
    (hw1 : exp (s + θ * I) ≠ 1) :
    ((N, exp (s + θ * I)) ∈ g.normalizedTubeDomain .horizontalDeck ∧ g.normalizedTubeChart .horizontalDeck (N, exp (s + θ * I)) ∈ g.middlePieceAwayFromCorners) ↔
      (-g.depth / 2 ≤ s ∧ s ≤ g.depth / 2 ∧ 0 ≤ shiftedThirdNeighborOffset g s θ) := by
  have hN0 : N ≠ 0 := by intro h; rw [h, norm_zero] at hN; norm_num at hN
  rw [(hMem g hg .horizontalDeck (N, exp (s + θ * I)) hN0 (exp_ne_zero _) hw1).2.1 hN]
  exact forall_cutLevel_le_neighborOffset_iff hL s θ

lemma cexp_ne_one_of_areaCoord_gt {s θ : ℝ} (h1 : -1 < g.twists.angularTwist θ) (h2 : g.twists.angularTwist θ < 1)
    (hs : -g.twists.angularTwist θ / 2 < g.areaCoord s) : exp (s + θ * I) ≠ 1 := by
  intro h
  obtain ⟨e1, e2⟩ := eq_zero_and_eq_zero_of_exp_eq_one h1 h2 h
  subst e1 e2
  rw [angularTwist_zero, areaCoord_zero] at hs; norm_num at hs

end HorizontalDeckPairFamily
end MonopoleEquations
