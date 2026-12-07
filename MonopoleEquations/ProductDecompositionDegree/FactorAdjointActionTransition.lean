import MonopoleEquations.ProductDecompositionDegree.FactorLiftLinearConstParts
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace FactorRestrictionExtension
variable {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {P : QuaternionicRepresentation r s V} {P₁ : QuaternionicRepresentation r s₁ V₁} {Q : QuaternionicRepresentation r s W} {σ : Fin s₁ → Fin s}
  {ι : V₁ →L[ℝ] V} {ρ : V →L[ℝ] V₁} {ι' : W →L[ℝ] V} {ρ' : V →L[ℝ] W} {b₀ : Fin s}

theorem parts_gaugeToFibreAlgebra {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V} (hW : FibreAlgebraOperationsContinuousLinear) (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) :
    (P.gaugeToFibreAlgebra g).gaugePart = g ∧ (P.gaugeToFibreAlgebra g).adjointPart = InfinitesimalGaugeAlgebra.adjointAction g ∧ (P.gaugeToFibreAlgebra g).positivePart = P.groupAction g ∧ (P.gaugeToFibreAlgebra g).negativePart = P.groupAction g := by
  unfold QuaternionicRepresentation.gaugeToFibreAlgebra; exact fibreAlgebra_mk_parts hW hP _ _ _ _

theorem adjointAction_basisVector_of_norm_eq_one {g : GaugeAmbientAlgebra r s} (hn : ‖g.2 b₀‖ = 1) : InfinitesimalGaugeAlgebra.adjointAction g (InfinitesimalGaugeAlgebra.basisVector (.inr b₀)) = InfinitesimalGaugeAlgebra.basisVector (.inr b₀) := by
  ext (⟨a, k⟩ | b)
  · simp [InfinitesimalGaugeAlgebra.adjointAction_inl, basisVector_apply]
  · rw [InfinitesimalGaugeAlgebra.adjointAction_inr]
    by_cases h : b = b₀
    · subst h; simp [hn]
    · simp [basisVector_apply, h]

theorem transition_mem_overlap_swap {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {a b : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.overlap a b) : 𝒜.transition a b x ∈ 𝒜.overlap b a := by
  refine ⟨(𝒜.chart b).map_source hx.2, ?_⟩
  show (𝒜.chart b).symm ((𝒜.chart b) ((𝒜.chart a).symm x)) ∈ (𝒜.chart a).source
  rw [(𝒜.chart b).left_inv hx.2]; exact (𝒜.chart a).map_target hx.1

theorem groupAction_conj_extendByConst (hQ : Q.IsQuaternionicUnitary) (hσ : Function.Injective σ) (hb : b₀ ∉ Set.range σ)
    {l : GaugeAmbientAlgebra r s₁ →L[ℝ] W →L[ℝ] W} (hl : ∀ g : GaugeAmbientAlgebra r s, g.2 b₀ = 1 → Q.groupAction g = l (GaugeAmbientAlgebra.restrict σ g))
    (c : ℍ) (g : GaugeAmbientAlgebra r s) (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (h : GaugeAmbientAlgebra r s₁) :
    Q.quaternionMul c * Q.groupAction g * l h = Q.groupAction (g * extendByConst σ 1 h * star g) * (Q.quaternionMul c * Q.groupAction g) ∧
    Q.groupAction (g * extendByConst σ 1 h * star g) = l (GaugeAmbientAlgebra.restrict σ g * h * star (GaugeAmbientAlgebra.restrict σ g)) := by
  have hy : l h = Q.groupAction (extendByConst σ 1 h) := by rw [hl _ (extendByConst_snd_apply_of_not_mem_range hb 1 h), restrict_extendByConst hσ]
  refine ⟨by rw [hy]; exact quaternionMul_groupAction_mul_groupAction_conj hQ c g _ (Unitary.star_mul_self_of_mem hg), ?_⟩
  have h1 : (g * extendByConst σ 1 h * star g).2 b₀ = 1 := by
    simp only [Prod.snd_mul, Prod.snd_star, Pi.mul_apply, Pi.star_apply, extendByConst_snd_apply_of_not_mem_range hb, mul_one]
    exact congrFun (congrArg Prod.snd (Unitary.mul_star_self_of_mem hg)) b₀
  rw [hl _ h1, restrict_mul, restrict_mul, restrict_extendByConst hσ]; rfl

end FactorRestrictionExtension
end MonopoleEquations
