import MonopoleEquations.ProductDecompositionDegree.PassiveConfigActionLocalOperator
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PassiveActionComplexLinearity

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem inner_sumMap_zero_left (π : V →L[ℝ] V) (z z' : ConfigurationFibre r s V) :
    ⟪orthogonalSumMap (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s)) π z, orthogonalSumMap (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s)) π z'⟫ =
      ⟪π z.snd, π z'.snd⟫ := by
  show ⟪WithLp.toLp 2 ((0 : CotangentTensor (InfinitesimalGaugeAlgebra r s)), π z.snd), WithLp.toLp 2 ((0 : CotangentTensor (InfinitesimalGaugeAlgebra r s)), π z'.snd)⟫ = _
  rw [WithLp.prod_inner_apply]
  simp

theorem snd_configAction_add (w : FibreAlgebra r s V) (z : ConfigurationFibre r s V) (τ : CotangentTensor (FibreAlgebra r s V)) :
    (w.actOnConfig z + FibreAlgebra.negDerivMulStar τ w).snd = w.positivePart z.snd := by
  show (w.actOnConfig z).snd + (FibreAlgebra.negDerivMulStar τ w).snd = _
  show w.positivePart z.snd + 0 = _
  exact add_zero _

theorem exists_restrict_eq_of_injective {s₁ : ℕ} {σ : Fin s₁ → Fin s} (hσ : Function.Injective σ) (h : GaugeAmbientAlgebra r s₁) :
    ∃ g : GaugeAmbientAlgebra r s, GaugeAmbientAlgebra.restrict σ g = h :=
  ⟨(h.1, Function.extend σ h.2 1), Prod.ext rfl (funext fun i => hσ.extend_apply h.2 1 i)⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {𝒜 : FiniteAtlas X}
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {𝒮 : B.ScaledSystem}

theorem bilin_self_eq_of_forall_inner_self_eq {Wx : Type} [NormedAddCommGroup Wx] [InnerProductSpace ℝ Wx] {κ : TransitionCocycle 𝒜 Wx} (σ : InnerProductScale κ.smoothSections)
    (G : OrthonormalFrameMetric 𝒜) (j : ℕ) (ip : σ.CompletedLevel j →L[ℝ] σ.CompletedLevel j →L[ℝ] ℝ) (hip : ExtendsScaledL2Inner G σ j j 1 ip) (L : Wx → Wx)
    (p : σ.CompletedLevel j → σ.CompletedLevel j) (hp : ExtendsFibreMap σ σ j j L p) (u u' : κ.smoothSections)
    (h : ∀ b, ∀ x ∈ 𝒜.chartTarget b, ⟪L (u.1 b x), L (u.1 b x)⟫ = ⟪L (u'.1 b x), L (u'.1 b x)⟫) :
    ip (p (σ.toCompletedLevel j u)) (p (σ.toCompletedLevel j u)) = ip (p (σ.toCompletedLevel j u')) (p (σ.toCompletedLevel j u')) := by
  obtain ⟨v, hv, hpv⟩ := hp u
  obtain ⟨v', hv', hpv'⟩ := hp u'
  rw [hpv, hpv', hip, hip]
  congr 1
  apply PassiveActionComplexLinearity.integral_congr_of_eqOn
  intro b x hx
  show ⟪v.1 b x, v.1 b x⟫ = ⟪v'.1 b x, v'.1 b x⟫
  rw [hv b hx, hv' b hx]
  exact h b x hx

set_option maxHeartbeats 1600000 in
theorem inner_orthogonalSumMap_act_self_eq [Fact FibreAlgebraOperationsContinuousLinear] (geo : 𝒟.IsGeometric 𝒮) (hP : P.IsQuaternionicUnitary) (π₁ : V →L[ℝ] V)
    (hπ : ∀ h v, π₁ (P.groupAction h v) = P.groupAction h (π₁ v))
    (t : ℝ) (w : B.fibreAlgebraCocycle.smoothSections) (hw : w ∈ 𝒮.gaugeGroup) (u : B.configCocycle.smoothSections) (b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget b) :
    ⟪orthogonalSumMap (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s)) π₁ ((𝒮.gaugeAction t w u).1 b x),
      orthogonalSumMap (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s)) π₁ ((𝒮.gaugeAction t w u).1 b x)⟫ =
    ⟪orthogonalSumMap (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s)) π₁ (u.1 b x),
      orthogonalSumMap (0 : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s)) π₁ (u.1 b x)⟫ := by
  obtain ⟨h, hg, hwh⟩ := (geo.mem_gaugeGroup_iff w).1 hw
  have hact : (𝒮.gaugeAction t w u).1 b x = (w.1 b x).actOnConfig (u.1 b x) + FibreAlgebra.negDerivMulStar ((𝒮.covDeriv t w).1 b x) (w.1 b x) := by
    have h0 : (𝒮.gaugeAction t w u).1 = (𝒮.configRep w u).1 + (𝒮.derivCoupling (𝒮.covDeriv t w) w).1 := rfl
    rw [h0, Pi.add_apply, Pi.add_apply, geo.configRep_apply w u b x hx, geo.derivCoupling_apply _ w b x hx]
  rw [inner_sumMap_zero_left, inner_sumMap_zero_left, hact, snd_configAction_add, hwh b x hx, toFibreAlgebra_positive_eq_groupAction hP, hπ, inner_groupAction_of_mem_unitary hP _ (hg.mem_unitary b x hx)]

end
end PassiveActionComplexLinearity
end MonopoleEquations
