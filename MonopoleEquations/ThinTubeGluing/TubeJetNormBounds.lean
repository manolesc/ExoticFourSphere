import MonopoleEquations.ThinTubeGluing.SolutionCount
import MonopoleEquations.ThinTubeGluing.LinearUnitarizer
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeZeroLocalization

theorem isBoundedTubeZero_of_le {K δ₁ δ₁' δ₂ R₁ R₃ : ℝ} {L : DeckLattice} {ρ : ℝ} {N : RealFourSpace → MatterSpace → EquationSpace} {h : GaugeAmbientAlgebra 2 2} {c : RealFourSpace → FieldSpace}
    (hz : IsBoundedTubeZero K δ₁ δ₂ R₁ R₃ L ρ N h c) (hd : δ₁ ≤ δ₁') : IsBoundedTubeZero K δ₁' δ₂ R₁ R₃ L ρ N h c :=
  { hz with framedDistSeedOrbit_le_of_le_radius := fun x hx hR => (hz.framedDistSeedOrbit_le_of_le_radius x hx hR).trans hd }

theorem jetNormLeOn_mono {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {K : Set RealFourSpace} {k k' : ℕ} {θ θ' : ℝ}
    {f : RealFourSpace → W} (h : JetNormLeOn K k θ f) (hk : k' ≤ k) (hθ : θ ≤ θ') : JetNormLeOn K k' θ' f :=
  fun x hx j hj => (h x hx j (hj.trans hk)).trans hθ

theorem jetNormLeOn_congr_of_eqOn {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {K U : Set RealFourSpace} {k : ℕ} {θ : ℝ}
    {f f' : RealFourSpace → W} (h : JetNormLeOn K k θ f) (hU : IsOpen U) (hK : K ⊆ U) (he : EqOn f f' U) :
    JetNormLeOn K k θ f' := by
  intro x hx j hj
  have hev : f =ᶠ[𝓝 x] f' := Filter.eventuallyEq_of_mem (hU.mem_nhds (hK hx)) he
  rw [← (hev.iteratedFDeriv ℝ j).eq_of_nhds]
  exact h x hx j hj

theorem exists_pos_le_of_finite {I : Type} [Finite I] (f : I → ℝ) (hf : ∀ i, 0 < f i) : ∃ m > 0, ∀ i, m ≤ f i := by
  rcases isEmpty_or_nonempty I with hI | hI
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀, hf i₀, hi₀⟩

theorem isOpen_tube (hC : CoverCoordinateDeckProperties) (ρ : ℝ) : IsOpen (tube ρ) :=
  isOpen_lt hC.2.2.2.1 continuous_const

theorem box_subset_tube {a J ρ : ℝ} (h : J < ρ) : box a J ⊆ tube ρ := fun _ hx => lt_of_le_of_lt hx.2.2 h

theorem isCloseToModel_of_eqOn {k : ℕ} {θ ρ₀ ρ₁ : ℝ} {N₀ N : RealFourSpace → MatterSpace → EquationSpace} {L : DeckLattice} (hθ : 0 ≤ θ) (hm : L.mesh ≤ θ)
    (hU : IsOpen (tube ρ₁)) (hρ : ρ₀ < ρ₁) (hN : ∀ x ∈ tube ρ₁, N x = N₀ x) : IsCloseToModel k θ ρ₀ N₀ L branchedCoverMetric.orthonormalFrame N where
  mesh_le := hm
  norm_iteratedFDeriv_frame_sub_le := fun x _ j _ => by simp [hθ]
  norm_iteratedFDeriv_rhs_sub_le := fun x hx v j _ => by
    have hx' : x ∈ tube ρ₁ := box_subset_tube hρ hx
    have hev : (fun p : RealFourSpace × MatterSpace => N p.1 p.2 - N₀ p.1 p.2) =ᶠ[𝓝 (x, v)] fun _ => 0 := by
      filter_upwards [(hU.prod isOpen_univ).mem_nhds (mk_mem_prod hx' (mem_univ v))] with p hp
      rw [hN p.1 hp.1, sub_self]
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]
    simpa using hθ

theorem bifundamentalDoubletFirstRep_valid : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem one_one_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) : ((1, 1, g) : SpinGaugeMonoid 2 2) ∈ unitary (SpinGaugeMonoid 2 2) := by
  rw [Unitary.mem_iff]
  constructor
  · ext <;> simp [Unitary.star_mul_self_of_mem hg]
  · ext <;> simp [Unitary.mul_star_self_of_mem hg]

theorem positiveAction_one_one (g : GaugeAmbientAlgebra 2 2) (v : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction ((1, 1, g) : SpinGaugeMonoid 2 2) v = bifundamentalDoubletFirstRep.groupAction g v := by
  rw [LinearUnitarizer.positiveAction_apply, bifundamentalDoubletFirstRep_valid.quaternionMul_one]; rfl

theorem isSlice_groupAction_iff {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (Ψ φ : MatterSpace) :
    IsSlice (bifundamentalDoubletFirstRep.groupAction g Ψ) (bifundamentalDoubletFirstRep.groupAction g φ) ↔ IsSlice Ψ φ := by
  rw [← positiveAction_one_one, ← positiveAction_one_one]
  exact LinearUnitarizer.isSlice_positiveAction_iff bifundamentalDoubletFirstRep_valid (one_one_mem_unitary hg) Ψ φ

theorem isUnitaryGaugeOver_gaugeTransform {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
    (M : CompatibleMetric B) {g : 𝒜.LocalFamily (GaugeAmbientAlgebra 2 2)} (hg : B.IsGaugeTransformation g) {O : Set X} {δ : ℝ} {c₀ c₀' c : Configuration 𝒜 2 2 RepresentationSpace}
    (h0 : ∀ a, ∀ x ∈ 𝒜.chartTargetOver O a, (M.applyGauge g c₀').matterField a x = c₀.matterField a x) (hu : IsUnitaryGaugeOver c₀' c O δ) :
    IsUnitaryGaugeOver c₀ (M.applyGauge g c) O δ := by
  intro a x hx
  obtain ⟨hs, hn⟩ := hu a x hx
  have hgu := hg.mem_unitary a x hx.1
  rw [← h0 a x hx]
  simp only [CompatibleMetric.applyGauge]
  rw [← map_sub]
  exact ⟨(isSlice_groupAction_iff hgu _ _).2 hs, by rw [bifundamentalDoubletFirstRep_valid.norm_groupAction hgu]; exact hn⟩

end TubeZeroLocalization
end MonopoleEquations
