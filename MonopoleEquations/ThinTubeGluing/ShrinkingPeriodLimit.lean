import MonopoleEquations.ThinTubeGluing.DeformationOperatorProperties
open scoped ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions

namespace DeckInvariantLimits

theorem tendsto_apply_of_tendstoSmoothLocally {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ι}
    {f : ι → RealFourSpace → W} {G : RealFourSpace → W} (hS : TendstoSmoothLocally l univ f G) {z : ι → RealFourSpace} {y : RealFourSpace}
    (hz : Tendsto z l (𝓝 y)) : Tendsto (fun n => f n (z n)) l (𝓝 (G y)) := by
  have hGc : Continuous G := (contDiffOn_univ.1 hS.contDiffOn).continuous
  obtain ⟨ρ, hρ, hc⟩ := hS.tendsto_iteratedFDeriv y (mem_univ y) 0
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hG⟩ := Metric.continuous_iff.1 hGc y (ε / 2) (by linarith)
  have h1 := hc (ε / 4) (by linarith)
  have h2 : ∀ᶠ n in l, dist (z n) y < min ρ δ := (Metric.tendsto_nhds.1 hz) _ (lt_min hρ hδ)
  filter_upwards [h1, h2] with n hn hd
  have hzb : z n ∈ ball y ρ := lt_of_lt_of_le hd (min_le_left _ _)
  have e1 := hn.2 0 le_rfl (z n) hzb
  have e2 : ‖f n (z n) - G (z n)‖ ≤ ε / 4 := by
    have h4 := (iteratedFDeriv ℝ 0 (f n) (z n) - iteratedFDeriv ℝ 0 G (z n)).le_opNorm (fun _ => 0)
    simp only [sub_apply, iteratedFDeriv_zero_apply, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one] at h4
    exact h4.trans e1
  have e3 := hG (z n) (lt_of_lt_of_le hd (min_le_right _ _))
  calc dist (f n (z n)) (G y) ≤ dist (f n (z n)) (G (z n)) + dist (G (z n)) (G y) := dist_triangle _ _ _
    _ < ε := by rw [dist_eq_norm]; linarith

theorem forall_int_of_zero_of_iff_add_one (P : ℤ → Prop) (h0 : P 0) (hs : ∀ i, P i ↔ P (i + 1)) : ∀ i, P i := by
  intro i
  induction i using Int.induction_on with
  | zero => exact h0
  | succ n ih => exact (hs _).1 ih
  | pred n ih => exact (hs (-(n : ℤ) - 1)).2 (by simpa using ih)

theorem abs_floor_div_mul_sub_le (s c : ℝ) (hc : c ≠ 0) : |(⌊s / c⌋ : ℝ) * c - s| ≤ |c| := by
  have h1 := Int.floor_le (s / c)
  have h2 := Int.lt_floor_add_one (s / c)
  have he : (⌊s / c⌋ : ℝ) * c - s = ((⌊s / c⌋ : ℝ) - s / c) * c := by
    rw [sub_mul, div_mul_cancel₀ s hc]
  rw [he, abs_mul]
  have : |(⌊s / c⌋ : ℝ) - s / c| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  exact mul_le_of_le_one_left (abs_nonneg _) this

theorem deckTransform_three_mul_eq_ofCoords (hω : cubeRootOfUnity ^ 3 = 1) (L : DeckLattice) (a b : ℤ) (x : RealFourSpace) :
    L.deckTransform (3 * a) b x = ofCoords (planeComplexCoord x) (x 1 + 3 * a * L.screwShift) (x 3 + b * L.translationPeriod) := by
  unfold DeckLattice.deckTransform
  have : cubeRootOfUnity ^ (3 * a) = 1 := by
    rw [zpow_mul, show cubeRootOfUnity ^ (3 : ℤ) = cubeRootOfUnity ^ 3 by norm_cast, hω, one_zpow]
  rw [this, one_mul]
  push_cast
  ring_nf

theorem apply_deckTransform_three_mul_eq_of_generators (hC : CoverCoordinateDeckProperties) {W : Type} (L : DeckLattice) (ρ : ℝ) (F : RealFourSpace → W)
    (h : ∀ x ∈ tube ρ, F (L.deckTransform 3 0 x) = F x ∧ F (L.translation x) = F x) :
    ∀ a b : ℤ, ∀ x ∈ tube ρ, F (L.deckTransform (3 * a) b x) = F x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h16, -⟩ := hC
  obtain ⟨-, -, h0, hcomp, hsR, -⟩ := h16 L
  have hmem : ∀ a b x, x ∈ tube ρ → L.deckTransform a b x ∈ tube ρ := by
    intro a b x hx
    change threeHalvesRadius x < ρ at hx; change threeHalvesRadius (L.deckTransform a b x) < ρ
    rw [(hsR a b x).1]; exact hx
  have hQ : ∀ b : ℤ, ∀ x ∈ tube ρ, F (L.deckTransform 0 b x) = F x := by
    refine forall_int_of_zero_of_iff_add_one _ (fun x _ => by rw [h0]) (fun i => ?_)
    have key : ∀ x ∈ tube ρ, F (L.deckTransform 0 (i + 1) x) = F (L.deckTransform 0 i x) := by
      intro x hx
      have := (h (L.deckTransform 0 i x) (hmem _ _ _ hx)).2
      rw [DeckLattice.translation, hcomp] at this
      simpa [add_comm] using this
    constructor
    · intro hi x hx; rw [key x hx, hi x hx]
    · intro hi x hx; rw [← key x hx, hi x hx]
  intro a b
  refine forall_int_of_zero_of_iff_add_one (fun a => ∀ x ∈ tube ρ, F (L.deckTransform (3 * a) b x) = F x) (by simpa using hQ b) (fun i => ?_) a
  have key : ∀ x ∈ tube ρ, F (L.deckTransform (3 * (i + 1)) b x) = F (L.deckTransform (3 * i) b x) := by
    intro x hx
    have := (h (L.deckTransform (3 * i) b x) (hmem _ _ _ hx)).1
    rw [hcomp] at this
    rw [← this]; congr 2 <;> ring
  constructor
  · intro hi x hx; rw [key x hx, hi x hx]
  · intro hi x hx; rw [← key x hx, hi x hx]

end DeckInvariantLimits

open DeckInvariantLimits in
theorem shrinkingPeriodLimitFactorsThroughPlane [Fact SmoothLocalCompactness] [Fact CoverCoordinateDeckProperties] : ShrinkingPeriodLimitFactorsThroughPlane := by
  intro ι W _ _ _ l L ρ f hρ hmesh hinv hB
  obtain ⟨G, hG⟩ := (Fact.out : SmoothLocalCompactness) ι RealFourSpace W l univ f isOpen_univ hB
  have hC : CoverCoordinateDeckProperties := Fact.out
  obtain ⟨-, -, -, -, -, -, -, h8, -, h10, -, -, -, h14, -, h16, -⟩ := hC
  have hpt : Continuous (fun p : ℂ × ℝ × ℝ => ofCoords p.1 p.2.1 p.2.2) := h10.continuous
  have key : ∀ x s t, G (ofCoords (planeComplexCoord x) (x 1 + s) (x 3 + t)) = G x := by
    intro x s t
    have ha : Tendsto (fun n => 3 * (⌊s / (3 * (L n).screwShift)⌋ : ℝ) * (L n).screwShift) l (𝓝 s) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (by simpa using hmesh.const_mul 3)
      have hsh := (L n).screwShift_ne_zero
      have := abs_floor_div_mul_sub_le s (3 * (L n).screwShift) (by positivity)
      rw [Real.norm_eq_abs, show 3 * (⌊s / (3 * (L n).screwShift)⌋ : ℝ) * (L n).screwShift =
        (⌊s / (3 * (L n).screwShift)⌋ : ℝ) * (3 * (L n).screwShift) by ring]
      refine this.trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
      have : |(L n).screwShift| ≤ (L n).mesh := le_max_left _ _
      linarith
    have hb : Tendsto (fun n => (⌊t / (L n).translationPeriod⌋ : ℝ) * (L n).translationPeriod) l (𝓝 t) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (by simpa using hmesh)
      have hpe := (L n).translationPeriod_pos
      have := abs_floor_div_mul_sub_le t (L n).translationPeriod hpe.ne'
      rw [Real.norm_eq_abs]
      refine this.trans ?_
      rw [abs_of_pos hpe]; exact le_max_right _ _
    have hz : Tendsto (fun n => ofCoords (planeComplexCoord x) (x 1 + 3 * (⌊s / (3 * (L n).screwShift)⌋ : ℝ) * (L n).screwShift)
        (x 3 + (⌊t / (L n).translationPeriod⌋ : ℝ) * (L n).translationPeriod)) l (𝓝 (ofCoords (planeComplexCoord x) (x 1 + s) (x 3 + t))) := by
      have hh : Tendsto (fun n => (planeComplexCoord x, x 1 + 3 * (⌊s / (3 * (L n).screwShift)⌋ : ℝ) * (L n).screwShift,
          x 3 + (⌊t / (L n).translationPeriod⌋ : ℝ) * (L n).translationPeriod)) l (𝓝 (planeComplexCoord x, x 1 + s, x 3 + t)) := by
        refine tendsto_const_nhds.prodMk_nhds (Tendsto.prodMk_nhds ?_ ?_)
        · simpa [add_assoc, mul_assoc] using (tendsto_const_nhds (x := x 1)).add ha
        · exact (tendsto_const_nhds (x := x 3)).add hb
      exact (hpt.tendsto _).comp hh
    have e1 := tendsto_apply_of_tendstoSmoothLocally hG hz
    have e2 := tendsto_apply_of_tendstoSmoothLocally hG (tendsto_const_nhds (x := x))
    have hev : ∀ᶠ n in (l : Filter ι), f n (ofCoords (planeComplexCoord x) (x 1 + 3 * (⌊s / (3 * (L n).screwShift)⌋ : ℝ) * (L n).screwShift)
        (x 3 + (⌊t / (L n).translationPeriod⌋ : ℝ) * (L n).translationPeriod)) = f n x := by
      filter_upwards [hinv, hρ.eventually_gt_atTop (threeHalvesRadius x)] with n hn hx
      have := apply_deckTransform_three_mul_eq_of_generators Fact.out (L n) (ρ n) (f n) hn ⌊s / (3 * (L n).screwShift)⌋ ⌊t / (L n).translationPeriod⌋ x hx
      rw [deckTransform_three_mul_eq_ofCoords h14] at this
      exact this
    exact tendsto_nhds_unique (e1.congr' hev) e2
  have hGs : ContDiff ℝ ∞ G := contDiffOn_univ.1 hG.contDiffOn
  refine ⟨fun u => G (complexEmbedding u), ?_, ?_⟩
  · have hl : ContDiff ℝ ∞ (fun u : ℂ => ofCoords u 0 0) :=
      h10.comp (contDiff_id.prodMk (contDiff_const (c := ((0 : ℝ), (0 : ℝ)))))
    have : (fun u : ℂ => ofCoords u 0 0) = complexEmbedding := funext h8
    rw [this] at hl
    exact hGs.comp hl
  · have hfun : (fun x => G (complexEmbedding (planeComplexCoord x))) = G := by
      funext x
      have := key x (-(x 1)) (-(x 3))
      rw [add_neg_cancel, add_neg_cancel, h8] at this
      exact this
    rw [hfun]; exact hG

instance instFactShrinkingPeriodLimitFactorsThroughPlane [Fact SmoothLocalCompactness] [Fact CoverCoordinateDeckProperties] : Fact ShrinkingPeriodLimitFactorsThroughPlane :=
  ⟨shrinkingPeriodLimitFactorsThroughPlane⟩

end MonopoleEquations
