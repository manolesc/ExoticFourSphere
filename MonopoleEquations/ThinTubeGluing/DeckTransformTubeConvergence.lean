import MonopoleEquations.ThinTubeGluing.TubeFieldFamilies
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceAlgebra
import MonopoleEquations.BubblingCompactness.FactorwiseNormalization
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceProperties
import MonopoleEquations.BubblingCompactness.UltrafilterSmoothLimit
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundOperations
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundComp
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.ThinTubeGluing.IneffectiveKernelIntertwiner
open scoped ContDiff Topology Quaternion
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace ScrewMotionCocycle

theorem forall_int_of_zero_of_iff_succ (P : ℤ → Prop) (h0 : P 0) (hs : ∀ i, P i ↔ P (i + 1)) : ∀ i, P i := by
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
    refine forall_int_of_zero_of_iff_succ _ (fun x _ => by rw [h0]) (fun i => ?_)
    have key : ∀ x ∈ tube ρ, F (L.deckTransform 0 (i + 1) x) = F (L.deckTransform 0 i x) := by
      intro x hx
      have := (h (L.deckTransform 0 i x) (hmem _ _ _ hx)).2
      rw [DeckLattice.translation, hcomp] at this
      simpa [add_comm] using this
    constructor
    · intro hi x hx; rw [key x hx, hi x hx]
    · intro hi x hx; rw [← key x hx, hi x hx]
  intro a b
  refine forall_int_of_zero_of_iff_succ (fun a => ∀ x ∈ tube ρ, F (L.deckTransform (3 * a) b x) = F x) (by simpa using hQ b) (fun i => ?_) a
  have key : ∀ x ∈ tube ρ, F (L.deckTransform (3 * (i + 1)) b x) = F (L.deckTransform (3 * i) b x) := by
    intro x hx
    have := (h (L.deckTransform (3 * i) b x) (hmem _ _ _ hx)).1
    rw [hcomp] at this
    rw [← this]; congr 2 <;> ring
  constructor
  · intro hi x hx; rw [key x hx, hi x hx]
  · intro hi x hx; rw [← key x hx, hi x hx]

theorem ofCoords_zero_mem_tube [Fact CoverCoordinateDeckProperties] {ρ : ℝ} (hρ : 0 < ρ) (δ μ : ℝ) : ofCoords 0 δ μ ∈ tube ρ := by
  obtain ⟨-, -, -, -, -, h6, h7, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  show threeHalvesRadius _ < ρ
  rw [(h6 _).1, (h7 0 δ μ).1, norm_zero, Real.zero_rpow (by norm_num)]; exact hρ

theorem norm_ofCoords_zero_le (δ μ : ℝ) : ‖ofCoords 0 δ μ‖ ≤ |δ| + |μ| := by
  rw [EuclideanSpace.norm_eq]
  simp [ofCoords, Fin.sum_univ_four]
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [abs_nonneg δ, abs_nonneg μ, sq_abs δ, sq_abs μ, abs_mul_abs_self δ, abs_mul_abs_self μ]

theorem eventually_norm_sub_le_on_tube_of_mesh_tendsto_zero [Fact CoverCoordinateDeckProperties] {ι : Type} {l : Filter ι} {L : ι → DeckLattice} {ρ : ι → ℝ}
    {a : ι → RealFourSpace → GaugeAmbientAlgebra 2 2} {h' : GaugeAmbientAlgebra 2 2} (ha : TendstoSmoothLocally l univ a fun _ => h')
    (hmesh : ∀ θ > 0, ∀ᶠ n in l, (L n).mesh ≤ θ)
    (hper : ∀ᶠ n in l, 0 < ρ n ∧ (∀ x ∈ tube (ρ n), a n x = a n (ofCoords 0 (x 1) (x 3))) ∧
      ∀ x ∈ tube (ρ n), a n ((L n).deckTransform 3 0 x) = a n x ∧ a n ((L n).translation x) = a n x) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ x ∈ tube (ρ n), ‖a n x - h'‖ ≤ ε := by
  intro ε hε
  obtain ⟨-, -, -, -, -, -, h7, -, -, -, -, -, -, hω, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  obtain ⟨r, hr, hc⟩ := ha.tendsto_iteratedFDeriv 0 (mem_univ _) 0
  filter_upwards [hc ε hε, hmesh (r / 8) (by positivity), hper] with n hn hm hp
  intro x hx
  obtain ⟨hρ, hb, hpr⟩ := hp
  have hs : 3 * (L n).screwShift ≠ 0 := mul_ne_zero three_ne_zero (L n).screwShift_ne_zero
  have hp0 : (L n).translationPeriod ≠ 0 := (L n).translationPeriod_pos.ne'
  have hinv := apply_deckTransform_three_mul_eq_of_generators (Fact.out) (L n) (ρ n) (a n) hpr (-⌊x 1 / (3 * (L n).screwShift)⌋) (-⌊x 3 / (L n).translationPeriod⌋)
    (ofCoords 0 (x 1) (x 3)) (ofCoords_zero_mem_tube hρ _ _)
  rw [hb x hx, ← hinv, deckTransform_three_mul_eq_ofCoords hω, (h7 _ _ _).1, (h7 _ _ _).2.1, (h7 _ _ _).2.2]
  have e1 := abs_floor_div_mul_sub_le (x 1) (3 * (L n).screwShift) hs
  have e2 := abs_floor_div_mul_sub_le (x 3) (L n).translationPeriod hp0
  have hm1 : |(L n).screwShift| ≤ r / 8 := (le_max_left _ _).trans hm
  have hm2 : |(L n).translationPeriod| ≤ r / 8 := by
    rw [abs_of_pos (L n).translationPeriod_pos]; exact (le_max_right _ _).trans hm
  have hy : ‖ofCoords 0 (x 1 + 3 * ((-⌊x 1 / (3 * (L n).screwShift)⌋ : ℤ) : ℝ) * (L n).screwShift)
      (x 3 + ((-⌊x 3 / (L n).translationPeriod⌋ : ℤ) : ℝ) * (L n).translationPeriod)‖ < r := by
    refine (norm_ofCoords_zero_le _ _).trans_lt ?_
    have q1 : |x 1 + 3 * ((-⌊x 1 / (3 * (L n).screwShift)⌋ : ℤ) : ℝ) * (L n).screwShift| =
        |(⌊x 1 / (3 * (L n).screwShift)⌋ : ℝ) * (3 * (L n).screwShift) - x 1| := by
      rw [← abs_neg]; congr 1; push_cast; ring
    have q2 : |x 3 + ((-⌊x 3 / (L n).translationPeriod⌋ : ℤ) : ℝ) * (L n).translationPeriod| =
        |(⌊x 3 / (L n).translationPeriod⌋ : ℝ) * (L n).translationPeriod - x 3| := by
      rw [← abs_neg]; congr 1; push_cast; ring
    rw [q1, q2]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at e1
    linarith
  have := hn.2 0 le_rfl _ (mem_ball_zero_iff.2 hy)
  rwa [SmoothLocalConvergenceGaugeFields.norm_iteratedFDeriv_zero_sub_eq] at this

end ScrewMotionCocycle
end MonopoleEquations
