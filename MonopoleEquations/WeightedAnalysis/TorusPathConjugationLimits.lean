import MonopoleEquations.WeightedAnalysis.ScaledDerivBoundedWeight
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace TorusPathConjugation
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

section
variable [Fact FieldComponentProperties] [Fact FrameChangeActionProperties] [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] (D : CouplingPath)

theorem limitValue_mem_fibreAlgebraLimitSubspace (g : D.FibreAlgebraSectionSpace) : limitValue g ∈ D.fibreAlgebraLimitSubspace := g.1.snd.2
theorem fibreAlgebraAngularTransport_zero (z : ℂ) : D.fibreAlgebraAngularTransport 0 z = 0 := map_zero _
theorem gaugeAlgebraAngularTransport_zero (z : ℂ) : D.gaugeAlgebraAngularTransport 0 z = 0 := map_zero _

theorem fibreAlgebraFunction_isScaledDerivBounded (g : D.FibreAlgebraSectionSpace) : IsScaledDerivBounded 0 (fibreAlgebraFunction g) := by
  have h2 := isScaledDerivBounded_smul isScaledDerivBounded_cutoff (isScaledDerivBounded_fibreAlgebraAngularTransport D (limitValue_mem_fibreAlgebraLimitSubspace D g))
  have h3 := isScaledDerivBounded_smul isScaledDerivBounded_connectionWeight (g.2.2.1 0)
  exact isScaledDerivBounded_congr (((isScaledDerivBounded_const (scalarPart g • fibreOne)).add h2).add h3) fun z _ => rfl
theorem gaugeAlgebraFunction_isScaledDerivBounded (ξ : D.GaugeAlgebraSectionSpace) : IsScaledDerivBounded 0 (gaugeAlgebraFunction ξ) := by
  have h2 := isScaledDerivBounded_smul isScaledDerivBounded_cutoff (isScaledDerivBounded_gaugeAlgebraAngularTransport D ξ.1.2)
  have h3 := isScaledDerivBounded_smul isScaledDerivBounded_connectionWeight (ξ.2.2.1 0)
  exact isScaledDerivBounded_congr (h2.add h3) fun z _ => rfl
theorem fibreAlgebraFunction_eq_fibreNegationSymmetry_neg (g : D.FibreAlgebraSectionSpace) {z : ℂ} (hz : z ∈ originComplement) : fibreAlgebraFunction g z = fibreNegationSymmetry (fibreAlgebraFunction g (-z)) := by
  simp only [fibreAlgebraFunction, map_add, map_smul, fibreNegationSymmetry_fibreOne, cutoff_neg, connectionWeight_neg]
  rw [← fibreAlgebraAngularTransport_eq_negationSymmetry D (limitValue_mem_fibreAlgebraLimitSubspace D g) hz, ← g.2.2.2.2 z]
theorem gaugeAlgebraFunction_eq_gaugeNegationSymmetry_neg (ξ : D.GaugeAlgebraSectionSpace) {z : ℂ} (hz : z ∈ originComplement) : gaugeAlgebraFunction ξ z = gaugeNegationSymmetry (gaugeAlgebraFunction ξ (-z)) := by
  simp only [gaugeAlgebraFunction, map_add, map_smul, cutoff_neg, connectionWeight_neg]
  rw [← gaugeAlgebraAngularTransport_eq_negationSymmetry D ξ.1.2 hz, ← ξ.2.2.2.2 z]
theorem tendsto_fibreAlgebraFunction_cocompact (g : D.FibreAlgebraSectionSpace) : Tendsto (fibreAlgebraFunction g) (cocompact ℂ) (𝓝 (scalarPart g • fibreOne)) := by
  obtain ⟨K, hK, h⟩ := exists_norm_connectionWeight_smul_le_of_isRapidlyDecaying (g.2.2.1)
  refine tendsto_cocompact_of_norm_sub_le_inv_slowWeight hK fun z hz => ?_
  have hz0 : z ∈ originComplement := by
    show z ≠ 0; intro e; rw [e, norm_zero] at hz; linarith
  rw [fibreAlgebraFunction, (cutoff_spec z).2.2.2 hz, zero_smul, add_zero, add_sub_cancel_left]
  exact h z hz0
theorem tendsto_gaugeAlgebraFunction_cocompact (ξ : D.GaugeAlgebraSectionSpace) : Tendsto (gaugeAlgebraFunction ξ) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨K, hK, h⟩ := exists_norm_connectionWeight_smul_le_of_isRapidlyDecaying (ξ.2.2.1)
  refine tendsto_cocompact_of_norm_sub_le_inv_slowWeight hK fun z hz => ?_
  have hz0 : z ∈ originComplement := by
    show z ≠ 0; intro e; rw [e, norm_zero] at hz; linarith
  rw [gaugeAlgebraFunction, (cutoff_spec z).2.2.2 hz, zero_smul, zero_add, sub_zero]
  exact h z hz0
theorem tendsto_fibreAlgebraFunction_nhdsWithin_zero (g : D.FibreAlgebraSectionSpace) :
    Tendsto (fun r : ℝ => fibreAlgebraFunction g r) (𝓝[>] 0) (𝓝 (scalarPart g • fibreOne + limitValue g)) := by
  obtain ⟨K, hK, h⟩ := exists_norm_connectionWeight_smul_le_of_isRapidlyDecaying (g.2.2.1)
  refine tendsto_of_norm_sub_le_mul_inv_slowWeight hK fun r hr hr2 => ?_
  have hn : ‖(r : ℂ)‖ = r := Complex.norm_of_nonneg hr.le
  have hz : (r : ℂ) ∈ originComplement := by
    show (r : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.2 hr.ne'
  have hp : D.fibreAlgebraAngularTransport (limitValue g) r = limitValue g := by
    show torusPathConj D.path.exponentsStart (Complex.arg (r : ℂ)) (limitValue g) = limitValue g
    rw [Complex.arg_ofReal_of_nonneg hr.le, torusPathConj_zero]
  rw [fibreAlgebraFunction, (cutoff_spec _).2.2.1 (by rw [hn]; exact hr2.le), one_smul, hp, add_sub_cancel_left]
  exact h _ hz
theorem tendsto_gaugeAlgebraFunction_nhdsWithin_zero (ξ : D.GaugeAlgebraSectionSpace) : Tendsto (fun r : ℝ => gaugeAlgebraFunction ξ r) (𝓝[>] 0) (𝓝 ξ.1.1) := by
  obtain ⟨K, hK, h⟩ := exists_norm_connectionWeight_smul_le_of_isRapidlyDecaying (ξ.2.2.1)
  refine tendsto_of_norm_sub_le_mul_inv_slowWeight hK fun r hr hr2 => ?_
  have hn : ‖(r : ℂ)‖ = r := Complex.norm_of_nonneg hr.le
  have hz : (r : ℂ) ∈ originComplement := by
    show (r : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.2 hr.ne'
  have hp : D.gaugeAlgebraAngularTransport ξ.1.1 r = ξ.1.1 := by
    show InfinitesimalGaugeAlgebra.adjointAction (torusExp D.path.exponentsStart (Complex.arg (r : ℂ))) ξ.1.1 = ξ.1.1
    rw [Complex.arg_ofReal_of_nonneg hr.le, torusExp_zero, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl
  rw [gaugeAlgebraFunction, (cutoff_spec _).2.2.1 (by rw [hn]; exact hr2.le), one_smul, hp, add_sub_cancel_left]
  exact h _ hz

theorem eventually_mem_puncturedPlane_cocompact : ∀ᶠ z in cocompact ℂ, z ∈ originComplement := isCompact_singleton.compl_mem_cocompact
theorem eventually_mem_puncturedPlane_nhdsWithin_zero : ∀ᶠ r : ℝ in 𝓝[>] 0, (r : ℂ) ∈ originComplement := by
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  show (r : ℂ) ≠ 0
  exact Complex.ofReal_ne_zero.2 hr.ne'

theorem eq_zero_of_connectionWeight_smul_eq_zero {σ : ModelFibreAlgebra →L[ℝ] ModelFibreAlgebra} (f : rapidEquivariantSubmodule σ) (h : ∀ z ∈ originComplement, connectionWeight z • f.1 z = 0) : f = 0 := by
  apply Subtype.ext
  funext z
  by_cases hz : z = 0
  · rw [hz]; exact f.2.2.1
  · rcases smul_eq_zero.1 (h z hz) with e | e
    · exact absurd e (connectionWeight_pos hz).ne'
    · exact e
theorem eq_zero_of_connectionWeight_smul_eq_zero_gaugeAlgebra {σ : GaugeAlgebra →L[ℝ] GaugeAlgebra} (f : rapidEquivariantSubmodule σ) (h : ∀ z ∈ originComplement, connectionWeight z • f.1 z = 0) : f = 0 := by
  apply Subtype.ext
  funext z
  by_cases hz : z = 0
  · rw [hz]; exact f.2.2.1
  · rcases smul_eq_zero.1 (h z hz) with e | e
    · exact absurd e (connectionWeight_pos hz).ne'
    · exact e

theorem eq_zero_of_fibreAlgebraFunction_eq_zero (g : D.FibreAlgebraSectionSpace) (h0 : ∀ z ∈ originComplement, fibreAlgebraFunction g z = 0) : g = 0 := by
  have hc : scalarPart g • fibreOne = 0 :=
    tendsto_nhds_unique (tendsto_fibreAlgebraFunction_cocompact D g) (tendsto_const_nhds.congr' (eventually_mem_puncturedPlane_cocompact.mono fun z hz => (h0 z hz).symm))
  have hcA : scalarPart g = 0 := by
    rcases smul_eq_zero.1 hc with e | e
    · exact e
    · exfalso
      have := congrArg FibreAlgebra.gaugePart e
      rw [gaugePart_fibreOne, gaugePart_zero] at this
      exact one_ne_zero this
  have hwA : limitValue g = 0 := by
    have := tendsto_nhds_unique (tendsto_fibreAlgebraFunction_nhdsWithin_zero D g)
      (tendsto_const_nhds.congr' (eventually_mem_puncturedPlane_nhdsWithin_zero.mono fun r hr => (h0 _ hr).symm))
    rwa [hcA, zero_smul, zero_add] at this
  have h2 : g.2 = 0 := eq_zero_of_connectionWeight_smul_eq_zero g.2 fun z hz => by
    have := h0 z hz
    rwa [fibreAlgebraFunction, hcA, hwA, fibreAlgebraAngularTransport_zero, zero_smul, smul_zero, zero_add, zero_add] at this
  have h1 : g.1 = 0 := by
    apply WithLp.ofLp_injective
    refine Prod.ext hcA ?_
    exact Subtype.ext hwA
  exact Prod.ext h1 h2
theorem eq_zero_of_gaugeAlgebraFunction_eq_zero (ξ : D.GaugeAlgebraSectionSpace) (h0 : ∀ z ∈ originComplement, gaugeAlgebraFunction ξ z = 0) : ξ = 0 := by
  have h1 : ξ.1.1 = 0 := tendsto_nhds_unique (tendsto_gaugeAlgebraFunction_nhdsWithin_zero D ξ)
      (tendsto_const_nhds.congr' (eventually_mem_puncturedPlane_nhdsWithin_zero.mono fun r hr => (h0 _ hr).symm))
  have h2 : ξ.2 = 0 := eq_zero_of_connectionWeight_smul_eq_zero_gaugeAlgebra ξ.2 fun z hz => by
    have := h0 z hz
    rwa [gaugeAlgebraFunction, h1, gaugeAlgebraAngularTransport_zero, smul_zero, zero_add] at this
  exact Prod.ext (Subtype.ext h1) h2

theorem fibreAlgebraFunction_add_and_smul (g h : D.FibreAlgebraSectionSpace) (c : ℝ) (z : ℂ) : fibreAlgebraFunction (g + h) z = fibreAlgebraFunction g z + fibreAlgebraFunction h z ∧ fibreAlgebraFunction (c • g) z = c • fibreAlgebraFunction g z := by
  have e1 : scalarPart (g + h) = scalarPart g + scalarPart h := rfl
  have e2 : limitValue (g + h) = limitValue g + limitValue h := rfl
  have e3 : scalarPart (c • g) = c * scalarPart g := rfl
  have e4 : limitValue (c • g) = c • limitValue g := rfl
  constructor
  · simp only [fibreAlgebraFunction, e1, e2]
    rw [show D.fibreAlgebraAngularTransport (limitValue g + limitValue h) z = D.fibreAlgebraAngularTransport (limitValue g) z + D.fibreAlgebraAngularTransport (limitValue h) z from map_add _ _ _]
    simp only [Prod.snd_add, Submodule.coe_add, Pi.add_apply, add_smul, smul_add]
    abel
  · simp only [fibreAlgebraFunction, e3, e4]
    rw [show D.fibreAlgebraAngularTransport (c • limitValue g) z = c • D.fibreAlgebraAngularTransport (limitValue g) z from map_smul _ _ _]
    simp only [Prod.smul_snd, Submodule.coe_smul, Pi.smul_apply, smul_add, mul_smul]
    rw [smul_comm (diskCutoff z) c, smul_comm (connectionWeight z) c]
theorem gaugeAlgebraFunction_add_and_smul (g h : D.GaugeAlgebraSectionSpace) (c : ℝ) (z : ℂ) : gaugeAlgebraFunction (g + h) z = gaugeAlgebraFunction g z + gaugeAlgebraFunction h z ∧ gaugeAlgebraFunction (c • g) z = c • gaugeAlgebraFunction g z := by
  constructor
  · simp only [gaugeAlgebraFunction, Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, smul_add]
    rw [show D.gaugeAlgebraAngularTransport (g.1.1 + h.1.1) z = D.gaugeAlgebraAngularTransport g.1.1 z + D.gaugeAlgebraAngularTransport h.1.1 z from map_add _ _ _, smul_add]
    abel
  · simp only [gaugeAlgebraFunction, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, Pi.smul_apply, smul_add]
    rw [show D.gaugeAlgebraAngularTransport (c • g.1.1) z = c • D.gaugeAlgebraAngularTransport g.1.1 z from map_smul _ _ _, smul_comm (diskCutoff z) c,
      smul_comm (connectionWeight z) c]
end
end TorusPathConjugation
end MonopoleEquations
