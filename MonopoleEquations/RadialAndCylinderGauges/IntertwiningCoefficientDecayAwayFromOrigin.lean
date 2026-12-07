import MonopoleEquations.RadialAndCylinderGauges.IntertwiningCoefficientScaledBounds
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace IntertwiningCoefficient
open PlanarFieldEquations

def fieldOfComponents (a : Fin 4 → GaugeAlgebra) (φ : MatterSpace) : FieldSpace := WithLp.toLp 2 (WithLp.toLp 2 a, φ)

theorem fieldSpace_ext {v w : FieldSpace} (h : ∀ i, v.fst i = w.fst i) (h2 : v.snd = w.snd) : v = w := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ h2
  apply WithLp.ofLp_injective 2
  funext i
  exact h i

def seedConnectionCoordOne : FieldSpace := fieldOfComponents ![0, (1 / 2 : ℝ) • diagonalBasisSum, 0, 0] 0
def seedConnectionCoordThree : FieldSpace := fieldOfComponents ![0, 0, 0, (1 / 2 : ℝ) • diagonalBasisSum] 0
def seedSpinorPart : FieldSpace := fieldOfComponents 0 basePointSpinor

theorem hyperbolicProductSeed_eq_tanh : hyperbolicProductSeed = fun z => (Real.tanh (Complex.reCLM z) • seedConnectionCoordOne + Real.tanh (Complex.imCLM z) • seedConnectionCoordThree) + seedSpinorPart := by
  funext z
  apply fieldSpace_ext
  · intro i
    fin_cases i <;> simp [hyperbolicProductSeed, fieldOfComponents, seedConnectionCoordOne, seedConnectionCoordThree, seedSpinorPart, smul_smul, div_eq_mul_inv]
  · simp [hyperbolicProductSeed, fieldOfComponents, seedConnectionCoordOne, seedConnectionCoordThree, seedSpinorPart]

theorem contDiff_tanh : ContDiff ℝ ∞ Real.tanh := by
  rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x => (Real.cosh_pos x).ne'

theorem contDiff_hyperbolicProductSeed : ContDiff ℝ ∞ hyperbolicProductSeed := by
  rw [hyperbolicProductSeed_eq_tanh]
  exact (((contDiff_tanh.comp Complex.reCLM.contDiff).smul contDiff_const).add
    ((contDiff_tanh.comp Complex.imCLM.contDiff).smul contDiff_const)).add contDiff_const

theorem norm_groupAction_of_mem_unitary {g : AmbientAlgebra} (hg : g ∈ unitary AmbientAlgebra) (v : MatterSpace) : ‖bifundamentalDoubletFirstRep.groupAction g v‖ = ‖v‖ := by
  have V : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := MonopoleEquations.QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary
  have h : ⟪bifundamentalDoubletFirstRep.groupAction g v, bifundamentalDoubletFirstRep.groupAction g v⟫ = ⟪v, v⟫ := by
    rw [V.inner_groupAction_left, ← ContinuousLinearMap.mul_apply, ← V.groupAction_mul, Unitary.star_mul_self_of_mem hg, V.groupAction_one,
      ContinuousLinearMap.one_apply]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (bifundamentalDoubletFirstRep.groupAction g v), norm_nonneg v]

section
variable [Fact AwayFromOriginCalculus] {A A' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A']
theorem allDerivsWeightedL2AwayFromOrigin_clm_apply {f : ℂ → A} (hs : ContDiffOn ℝ ∞ f puncturedPlane) (hf : AllDerivsWeightedL2AwayFromOrigin f) (L : A →L[ℝ] A') :
    AllDerivsWeightedL2AwayFromOrigin fun z => L (f z) :=
  (((Fact.out : AwayFromOriginCalculus) A A' A').1 f hs hf).2.2.2.2.2.2.1 L
theorem allDerivsWeightedL2AwayFromOrigin_add {f g : ℂ → A} (hs : ContDiffOn ℝ ∞ f puncturedPlane) (hf : AllDerivsWeightedL2AwayFromOrigin f) (hgs : ContDiffOn ℝ ∞ g puncturedPlane)
    (hg : AllDerivsWeightedL2AwayFromOrigin g) : AllDerivsWeightedL2AwayFromOrigin fun z => f z + g z :=
  (((Fact.out : AwayFromOriginCalculus) A A A).1 f hs hf).2.2.2.2.2.1 g hgs hg
theorem allDerivsWeightedL2AwayFromOrigin_congr_of_eqOn {f g : ℂ → A} (hs : ContDiffOn ℝ ∞ f puncturedPlane) (hf : AllDerivsWeightedL2AwayFromOrigin f) (h : Set.EqOn f g puncturedPlane) : AllDerivsWeightedL2AwayFromOrigin g :=
  (((Fact.out : AwayFromOriginCalculus) A A A).1 f hs hf).2.2.2.2.1 g h
end

theorem allDerivsWeightedL2AwayFromOrigin_intertwiningCoeff [Fact AwayFromOriginCalculus] {a a' : ℂ → GaugeAlgebra} (ha : ContDiffOn ℝ ∞ a puncturedPlane) (ha' : ContDiffOn ℝ ∞ a' puncturedPlane)
    (hf : AllDerivsWeightedL2AwayFromOrigin a) (hf' : AllDerivsWeightedL2AwayFromOrigin a') : AllDerivsWeightedL2AwayFromOrigin (intertwiningCoeff a a') :=
  allDerivsWeightedL2AwayFromOrigin_add ((mulRightBilin ∘L InfinitesimalGaugeAlgebra.toGaugeAlgebra).contDiff.comp_contDiffOn ha) (allDerivsWeightedL2AwayFromOrigin_clm_apply ha hf _)
    (((-mulLeftBilin) ∘L InfinitesimalGaugeAlgebra.toGaugeAlgebra).contDiff.comp_contDiffOn ha') (allDerivsWeightedL2AwayFromOrigin_clm_apply ha' hf' _)

theorem exists_forall_le_norm_of_eventually_cocompact {p : ℂ → Prop} (h : ∀ᶠ z in cocompact ℂ, p z) : ∃ R, ∀ z : ℂ, R ≤ ‖z‖ → p z := by
  obtain ⟨t, ht, hts⟩ := mem_cocompact.1 h
  obtain ⟨R, hR⟩ := ht.isBounded.subset_closedBall 0
  refine ⟨R + 1, fun z hz => hts fun hzt => ?_⟩
  have := hR hzt
  rw [mem_closedBall, dist_zero_right] at this
  linarith

end IntertwiningCoefficient
end MonopoleEquations
