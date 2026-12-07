import MonopoleEquations.ThinTubeGluing.TubeKernelBasicEstimates
open scoped Topology RealInnerProductSpace ContDiff
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace PeriodicTubeKernelCompactness

theorem deckTransform_properties (hC : CoverCoordinateDeckProperties) (L : DeckLattice) : 0 < L.area ∧ 0 < L.mesh ∧ (∀ x, L.deckTransform 0 0 x = x) ∧
    (∀ a b a' b' x, L.deckTransform a b (L.deckTransform a' b' x) = L.deckTransform (a + a') (b + b') x) ∧
    (∀ a b x, threeHalvesRadius (L.deckTransform a b x) = threeHalvesRadius x ∧ branchedCoverMetric.volumeDensity (planeComplexCoord (L.deckTransform a b x)) = branchedCoverMetric.volumeDensity (planeComplexCoord x)) ∧
    (∀ a b, ContDiff ℝ ∞ (L.deckTransform a b) ∧ MeasurePreserving (L.deckTransform a b) volume volume ∧ Isometry (L.deckTransform a b)) ∧
    (∀ x, L.deckTransform 3 0 x = ofCoords (planeComplexCoord x) (x 1 + 3 * L.screwShift) (x 3)) ∧
    (∀ x, ∃! p : ℤ × ℤ, L.deckTransform p.1 p.2 x ∈ L.fundamentalCell) ∧ MeasurableSet L.fundamentalCell ∧
    ∀ x ∈ L.fundamentalCell, |x 1| ≤ L.mesh ∧ |x 3| ≤ L.mesh := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 L

theorem deckTransform_mem_tube (hC : CoverCoordinateDeckProperties) (L : DeckLattice) {ρ : ℝ} (a b : ℤ) {x : RealFourSpace} (hx : x ∈ tube ρ) :
    L.deckTransform a b x ∈ tube ρ := by
  show threeHalvesRadius (L.deckTransform a b x) < ρ
  rw [((deckTransform_properties hC L).2.2.2.2.1 a b x).1]; exact hx

theorem deckTransform_comp (hC : CoverCoordinateDeckProperties) (L : DeckLattice) (a b a' b' : ℤ) (x : RealFourSpace) :
    L.deckTransform a b (L.deckTransform a' b' x) = L.deckTransform (a + a') (b + b') x := (deckTransform_properties hC L).2.2.2.1 a b a' b' x

theorem apply_deckTransform_mul_eq_of_invariant {W : Type} (hC : CoverCoordinateDeckProperties) (L : DeckLattice) {ρ : ℝ} (p q : ℤ) (f : RealFourSpace → W)
    (hf : ∀ x ∈ tube ρ, f (L.deckTransform p q x) = f x) : ∀ k : ℤ, ∀ x ∈ tube ρ, f (L.deckTransform (k * p) (k * q) x) = f x := by
  intro k
  induction k using Int.induction_on with
  | zero => intro x _; simp only [zero_mul]; rw [(deckTransform_properties hC L).2.2.1 x]
  | succ i ih =>
    intro x hx
    have : L.deckTransform ((i + 1 : ℤ) * p) ((i + 1 : ℤ) * q) x = L.deckTransform p q (L.deckTransform (i * p) (i * q) x) := by
      rw [deckTransform_comp hC]; congr 1 <;> ring
    rw [this, hf _ (deckTransform_mem_tube hC L _ _ hx), ih x hx]
  | pred i ih =>
    intro x hx
    have : L.deckTransform p q (L.deckTransform ((-i - 1 : ℤ) * p) ((-i - 1 : ℤ) * q) x) = L.deckTransform (-i * p) (-i * q) x := by
      rw [deckTransform_comp hC]; congr 1 <;> ring
    rw [← hf _ (deckTransform_mem_tube hC L _ _ hx), this, ih x hx]

theorem apply_deckTransform_three_zero_eq (hC : CoverCoordinateDeckProperties) (hA : FrameChangeActionProperties) {L : DeckLattice} {ρ : ℝ} {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2))
    (h3 : ∀ v, fieldSymmetryAction (rotationLift thirdTurnAngle h ^ 3) v = v) {w : RealFourSpace → FieldSpace} (hw : IsDeckEquivariantField L ρ h w) :
    ∀ x ∈ tube ρ, w (L.deckTransform 3 0 x) = w x := by
  intro x hx
  set R := rotationLift thirdTurnAngle h
  have hR : R ∈ unitary (SpinGaugeMonoid 2 2) := hA.2.2.2.2.1 thirdTurnAngle h hh
  have hRR : R * R ∈ unitary (SpinGaugeMonoid 2 2) := mul_mem hR hR
  have m1 : ∀ v, fieldSymmetryAction (R * (R * R)) v = fieldSymmetryAction R (fieldSymmetryAction R (fieldSymmetryAction R v)) := fun v => by
    rw [(hA.1 R (R * R) hR hRR).1, (hA.1 R R hR hR).1]
  have hx1 : L.screwMotion x ∈ tube ρ := deckTransform_mem_tube hC L 1 0 hx
  have hx2 : L.screwMotion (L.screwMotion x) ∈ tube ρ := deckTransform_mem_tube hC L 1 0 hx1
  have e3 : L.screwMotion (L.screwMotion (L.screwMotion x)) = L.deckTransform 3 0 x := by
    simp only [DeckLattice.screwMotion]; rw [deckTransform_comp hC, deckTransform_comp hC]; norm_num
  rw [(hw x hx).1, (hw _ hx1).1, (hw _ hx2).1, ← m1, ← pow_three, h3, e3]

theorem apply_deckTransform_three_mul_eq (hC : CoverCoordinateDeckProperties) (hA : FrameChangeActionProperties) {L : DeckLattice} {ρ : ℝ} {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2))
    (h3 : ∀ v, fieldSymmetryAction (rotationLift thirdTurnAngle h ^ 3) v = v) {w : RealFourSpace → FieldSpace} (hw : IsDeckEquivariantField L ρ h w) :
    ∀ a b : ℤ, ∀ x ∈ tube ρ, w (L.deckTransform (3 * a) b x) = w x := by
  intro a b x hx
  have h1 := apply_deckTransform_mul_eq_of_invariant hC L 3 0 w (apply_deckTransform_three_zero_eq hC hA hh h3 hw) a
  have h2 := apply_deckTransform_mul_eq_of_invariant hC L 0 1 w (fun y hy => ((hw y hy).2).symm) b
  have : L.deckTransform (3 * a) b x = L.deckTransform (a * 3) (a * 0) (L.deckTransform (b * 0) (b * 1) x) := by
    rw [deckTransform_comp hC]; congr 1 <;> ring
  rw [this, h1 _ (deckTransform_mem_tube hC L _ _ hx), h2 x hx]

theorem abs_floor_div_mul_sub_le (s p : ℝ) (hs : s ≠ 0) : |(⌊p / s⌋ : ℝ) * s - p| ≤ |s| := by
  set q := p / s
  have hq : q * s = p := div_mul_cancel₀ p hs
  have h1 := Int.floor_le q
  have h2 := Int.lt_floor_add_one q
  have : (⌊q⌋ : ℝ) * s - p = ((⌊q⌋ : ℝ) - q) * s := by rw [sub_mul, hq]
  rw [this, abs_mul]
  have : |(⌊q⌋ : ℝ) - q| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  nlinarith [abs_nonneg s]

theorem tendsto_of_abs_sub_le_mul {s : ℕ → ℝ} {p : ℝ} {m : ℕ → ℝ} (C : ℝ) (hm : Tendsto m atTop (𝓝 0))
    (h : ∀ n, |s n - p| ≤ C * m n) : Tendsto s atTop (𝓝 p) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => (Real.norm_eq_abs _).le.trans (h n)) ?_
  simpa using hm.const_mul C

theorem continuous_ofCoords (hC : CoverCoordinateDeckProperties) : Continuous fun p : ℂ × ℝ × ℝ => ofCoords p.1 p.2.1 p.2.2 :=
  (hC.2.2.2.2.2.2.2.2.2.1).continuous

end PeriodicTubeKernelCompactness
end MonopoleEquations
