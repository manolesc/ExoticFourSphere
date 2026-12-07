import MonopoleEquations.APrioriEstimates.PerturbationAndUnitaryGauge
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations
namespace DiagonalTransitionInvariance

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem localize_transition {α : Type} (f : X → α) {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    𝒜.localize f b (𝒜.transition a b x) = 𝒜.localize f a x := by
  simp only [FiniteAtlas.localize, FiniteAtlas.transition, Function.comp]
  rw [(𝒜.chart b).left_inv hx.2]

theorem isContinuous_mul_of_tsupport_subset (h𝒜 : 𝒜.IsAdmissible) {u : X → ℝ} (hu : Continuous u) {O : Set X} (hO : IsOpen O)
    (hs : tsupport u ⊆ O) {g : 𝒜.LocalFamily ℝ} (hc : ∀ a, ContinuousOn (g a) (𝒜.chartTargetOver O a))
    (hf : ∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver O a, g a x = g b (𝒜.transition a b x)) :
    𝒜.IsContinuous fun a x => 𝒜.localize u a x * g a x := by
  constructor
  · intro a b x hx
    show 𝒜.localize u a x * g a x = 𝒜.localize u b (𝒜.transition a b x) * g b (𝒜.transition a b x)
    rw [localize_transition u hx]
    by_cases hO' : (𝒜.chart a).symm x ∈ O
    · rw [hf a b x ⟨hx, h𝒜.overlap_subset a b hx, hO'⟩]
    · have : u ((𝒜.chart a).symm x) = 0 := image_eq_zero_of_notMem_tsupport (fun h => hO' (hs h))
      simp [FiniteAtlas.localize, this]
  · intro a x hx
    have hUo : IsOpen (𝒜.chartTarget a) := h𝒜.isOpen_chartTarget a
    by_cases hxO : x ∈ 𝒜.chartTargetOver O a
    · have hW := h𝒜.isOpen_chartImage O hO a
      have h1 : ContinuousAt (𝒜.localize u a) x := ((h𝒜.continuous_localize hu).2 a).continuousAt (hUo.mem_nhds hx)
      have h2 : ContinuousAt (g a) x := (hc a).continuousAt (hW.mem_nhds hxO)
      exact (h1.mul h2).continuousWithinAt
    · have hxs : (𝒜.chart a).symm x ∉ tsupport u := fun h => hxO ⟨hx, hs h⟩
      have hopen : IsOpen (𝒜.chartTarget a ∩ (𝒜.chart a).symm ⁻¹' (tsupport u)ᶜ) :=
        (𝒜.chart a).continuousOn_symm.isOpen_inter_preimage hUo (isClosed_tsupport u).isOpen_compl
      have hev : (fun y => 𝒜.localize u a y * g a y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds ⟨hx, hxs⟩] with y hy
        have : u ((𝒜.chart a).symm y) = 0 := image_eq_zero_of_notMem_tsupport hy.2
        simp [FiniteAtlas.localize, this]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt

theorem isContinuous_of_continuousOn_of_transition_eq {g : 𝒜.LocalFamily ℝ} (hc : ∀ a, ContinuousOn (g a) (𝒜.chartTarget a))
    (hf : ∀ a b, ∀ x ∈ 𝒜.overlap a b, g a x = g b (𝒜.transition a b x)) : 𝒜.IsContinuous g := ⟨hf, hc⟩

end

section
variable {δ₀ : ℝ} {n : RepresentationSpace → RankTwoGaugeAlgebra}

structure IsDiagonalUnitaryTransition (k : SpinGaugeMonoid 2 2) : Prop where
  eq_diagonalGaugeElement : k = diagonalGaugeElement k.1 k.2.1
  mem_unitary : k ∈ unitary (SpinGaugeMonoid 2 2)
  normalizesImagI : NormalizesImagI k.1

theorem IsDiagonalUnitaryTransition.norm_fst_eq_one (hE : FieldEquationTransitionCovariance) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) {k : SpinGaugeMonoid 2 2} (h : IsDiagonalUnitaryTransition k) : ‖k.1‖ = 1 :=
  (hE.norm_action_of_mem_unitary hV h.mem_unitary).2.2.2.1

theorem IsDiagonalUnitaryTransition.snd_snd_mem_unitary (hE : FieldEquationTransitionCovariance) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) {k : SpinGaugeMonoid 2 2} (h : IsDiagonalUnitaryTransition k) :
    k.2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) :=
  (hE.norm_action_of_mem_unitary hV h.mem_unitary).2.2.2.2.2.1

theorem IsDiagonalUnitaryTransition.snd_snd_eq {k : SpinGaugeMonoid 2 2} (h : IsDiagonalUnitaryTransition k) : k.2.2 = (![k.1, k.1], 1) := by
  have := congrArg (fun z : SpinGaugeMonoid 2 2 => z.2.2) h.eq_diagonalGaugeElement
  simpa [diagonalGaugeElement] using this

theorem positiveAction_apply (k : SpinGaugeMonoid 2 2) (v : RepresentationSpace) : bifundamentalDoubletFirstRep.positiveAction k v = bifundamentalDoubletFirstRep.quaternionMul k.1 (bifundamentalDoubletFirstRep.groupAction k.2.2 v) := rfl

theorem positiveAction_firstRepBasePointAtOne (hE : FieldEquationTransitionCovariance) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hT : OrbitTubularNeighborhood δ₀ n) {k : SpinGaugeMonoid 2 2} (h : IsDiagonalUnitaryTransition k) :
    bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne = firstRepBasePointAtOne := by
  rw [positiveAction_apply, h.snd_snd_eq]
  exact (hT.diagonal_fixes_seed_and_slice k.1 (h.norm_fst_eq_one hE hV) h.normalizesImagI).1

theorem seedOrbitPolynomial_positiveAction (hE : FieldEquationTransitionCovariance) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hP : SeedOrbitPolynomialBound) {k : SpinGaugeMonoid 2 2} (h : IsDiagonalUnitaryTransition k)
    (v : RepresentationSpace) : seedOrbitPolynomial (bifundamentalDoubletFirstRep.positiveAction k v) = seedOrbitPolynomial v := by
  rw [positiveAction_apply, hP.2.2.2.2 k.1 (h.norm_fst_eq_one hE hV) h.normalizesImagI, hP.2.2.2.1 _ (h.snd_snd_mem_unitary hE hV)]

theorem distSeedOrbit_positiveAction (hE : FieldEquationTransitionCovariance) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) (hT : OrbitTubularNeighborhood δ₀ n) {k : SpinGaugeMonoid 2 2} (h : IsDiagonalUnitaryTransition k)
    (v : RepresentationSpace) : distSeedOrbit (bifundamentalDoubletFirstRep.positiveAction k v) = distSeedOrbit v := by
  rw [positiveAction_apply, (hT.distSeedOrbit_invariant _).2.2 k.1 (h.norm_fst_eq_one hE hV) h.normalizesImagI, (hT.distSeedOrbit_invariant _).1 _ (h.snd_snd_mem_unitary hE hV)]

theorem norm_positiveAction (hE : FieldEquationTransitionCovariance) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2))
    (v : RepresentationSpace) : ‖bifundamentalDoubletFirstRep.positiveAction k v‖ = ‖v‖ := (hE.norm_action_of_mem_unitary hV hk).1 v

end
end DiagonalTransitionInvariance
end MonopoleEquations
