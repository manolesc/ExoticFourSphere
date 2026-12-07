import MonopoleEquations.APrioriEstimates.APrioriHypotheses
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations.ChartIndependentLocalBounds

theorem smoothStepUp_eq_zero_of_le {a t : ℝ} (h : t ≤ a - 1 / 4) : smoothStepUp a t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem smoothStepUp_eq_one_of_le {a t : ℝ} (h : a ≤ t) : smoothStepUp a t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem smoothStepUp_nonneg (a t : ℝ) : 0 ≤ smoothStepUp a t := Real.smoothTransition.nonneg _
theorem contDiff_smoothStepUp (a : ℝ) : ContDiff ℝ ∞ (smoothStepUp a) := by
  unfold smoothStepUp; exact Real.smoothTransition.contDiff.comp (by fun_prop)

theorem univ_prod_eq_setOf_snd_mem {α β : Type} (T : Set β) : (univ : Set α) ×ˢ T = {z | z.2 ∈ T} := by
  ext z; simp

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem mem_of_admissible_of_neg_one_le_depth {S : ConformalStructureData B} {Ω : Set X} (h : S.Admissible Ω) {p : X} (hp : -1 ≤ S.depth p) : p ∈ Ω :=
  h.tsupport_cutoff_subset (subset_tsupport _ (by simp [Function.mem_support, h.cutoff_eq_one_of_neg_one_le_depth p hp]))

theorem mem_of_one_add_mul_smoothStepUp_ne_one {S : ConformalStructureData B} {Ω : Set X} (h : S.Admissible Ω) {R c : ℝ} (hR : 4 ≤ R) {p : X}
    (hp : 1 + c * smoothStepUp (R - 4) (S.depth p) ≠ 1) : p ∈ Ω := by
  refine mem_of_admissible_of_neg_one_le_depth h ?_
  by_contra hlt
  push Not at hlt
  exact hp (by rw [smoothStepUp_eq_zero_of_le (by linarith), mul_zero, add_zero])

theorem isInteriorPerturbation_zero [MeasurableSpace X] {S : ConformalStructureData B} {ζ : X → ℝ} {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) :
    S.IsInteriorPerturbation ζ 0 C ε :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => by simpa using hC,
    ⟨0, continuous_const, by simpa using hε, fun _ _ _ _ _ => by simp [FiniteAtlas.localize]⟩⟩

theorem const_nonneg_of_quantitativeControl [MeasurableSpace X] {S : ConformalStructureData B} {Ω Y : Set X} {ζ : X → ℝ} {C R W ε v : ℝ}
    (h : S.QuantitativeControl Ω Y ζ C R W ε v) : 0 ≤ C := le_trans ENNReal.toReal_nonneg h.volume_le

theorem index_eq_zero_of_hasDiagonalTransitions [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
    [Fact VirtualDimensionFormulas] (hd : B.HasDiagonalTransitions) (M : CompatibleMetric B) : B.deformationPair.index M.frameGeometry = 0 := by
  refine (Fact.out : VirtualDimensionFormulas) X 𝒜 |>.2.1 B M ?_ ?_ ?_ <;> intro a b x hx <;> rw [hd a b x hx] <;> rfl

end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem isCompactModuli_of_isCompactModuliFamily_const {M : CompatibleMetric B} {c : GaugeFactor r s → ℝ} {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)}
    {O : Set (Configuration 𝒜 r s V)} {S : Set ℝ} {t₀ : ℝ} (ht : t₀ ∈ S)
    (h : IsCompactModuliFamily (fun _ => M) (fun _ => c) N {z | z.2 ∈ O} S) : M.IsCompactModuli c (N t₀) O := by
  refine ⟨fun z hz _ hsol => h.isIrreducible_of_isPerturbedSolution (t₀, z.2) hz.2 ht hsol, fun z hz => ?_⟩
  obtain ⟨φ, g, z₀, hφ, hg, hz₀, -, hsol, hlim, hconv⟩ :=
    h.exists_subseq_gauge_tendsto (fun k => (t₀, (z k).2)) (fun k => ⟨(hz k).1.2, ht, (hz k).2.2⟩)
  have h1 : z₀.1 = t₀ := tendsto_nhds_unique hlim tendsto_const_nhds
  have h0 : ∀ k, (z k).1 = 0 := fun k => (hz k).2.1
  refine ⟨φ, g, (0, z₀.2), hφ, hg, ⟨trivial, hz₀⟩, rfl, ?_, ?_, fun a => hconv a⟩
  · rw [h1] at hsol; exact hsol
  · simp only [h0]; exact tendsto_const_nhds

theorem isEquivariantPointwisePerturbation_zero : IsEquivariantPointwisePerturbation B (fun _ : ℝ => (0 : 𝒜.LocalFamily (V → EquationFibre r s V))) :=
  ⟨⟨fun _ => contDiffOn_const, fun _ _ _ _ _ _ => by simp⟩, fun _ _ _ _ _ _ _ => by simp [FibreAlgebra.actOnEquation]; rfl⟩

end
end MonopoleEquations.ChartIndependentLocalBounds
