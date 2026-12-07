import MonopoleEquations.ThinTubeGluing.EquivariantGaugeMixedJetEstimate
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace EquivariantGaugeLimit

theorem exists_seq_le_mul_half_pow {α : Type} (Nf : α → ℝ) (P : α → Prop) (N0 : ℝ) (g0 : α) (hP0 : P g0)
    (hN0 : Nf g0 ≤ N0) (hNn : ∀ g, 0 ≤ Nf g)
    (hstep : ∀ g, P g → Nf g ≤ N0 → ∃ g', P g' ∧ Nf g' ≤ Nf g / 2) :
    ∃ G : ℕ → α, ∀ n, P (G n) ∧ Nf (G n) ≤ N0 * (1 / 2) ^ n := by
  choose F hF1 hF2 using hstep
  let S : ℕ → {g : α // P g ∧ Nf g ≤ N0} := fun n => Nat.rec ⟨g0, hP0, hN0⟩
    (fun _ s => ⟨F s.1 s.2.1 s.2.2, hF1 _ _ _,
      (hF2 _ _ _).trans (by linarith [s.2.2, hNn s.1])⟩) n
  refine ⟨fun n => (S n).1, fun n => ⟨(S n).2.1, ?_⟩⟩
  induction n with
  | zero => show Nf g0 ≤ N0 * (1 / 2) ^ 0; simpa using hN0
  | succ n ih =>
    have h1 : Nf (S (n + 1)).1 ≤ Nf (S n).1 / 2 := hF2 _ _ _
    rw [pow_succ]
    linarith

theorem eventually_norm_lt_of_tendsto_zero {ι : Type} (V : ι → RealFourSpace → FieldSpace) (Nf : ι → ℝ) (l : Filter ι) (U : Set RealFourSpace) (C : ℝ)
    (hC : ∀ i, ∀ x ∈ U, ‖V i x‖ ^ 2 ≤ C * Nf i) (hN : Tendsto Nf l (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ U, ‖V i x‖ < ε := by
  intro ε hε
  have : Tendsto (fun i => C * Nf i) l (𝓝 0) := by simpa using hN.const_mul C
  filter_upwards [this.eventually (gt_mem_nhds (show (0:ℝ) < ε ^ 2 by positivity))] with i hi x hx
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ((hC i x hx).trans_lt hi)

end EquivariantGaugeLimit
end MonopoleEquations
