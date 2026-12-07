import MonopoleEquations.ConnectionsAndCurvature.CircleFactorExponential
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace CircleFactorFlatness
variable {r s : ℕ}

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem exists_isGaugeTransformation_eq_gaugeTransform [Fact SphereClosedFormsExact] [Fact ExactFormSelfDualIntegralEq] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus]
    [Fact HasEquivariantBundleMaps] [Fact HasAssociatedBundleCocycles] [Fact HasSmoothOperations] [Fact TwoFormDecomposition] [Fact AtlasPropertiesHold] (M : CompatibleMetric B)
    {A : Fin 𝒜.numCharts → GaugePotential r s} (S : Set (Fin s)) (hP : P.IsQuaternionicUnitary) (hT : Nonempty (InversionChartPair X))
    (hA : M.IsConnection A) (A₁ : Fin 𝒜.numCharts → GaugePotential r s) (hA₁ : M.IsConnection A₁)
    (hoff : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i α, (∀ b ∈ S, α ≠ .inr b) → A₁ a x i α = A a x i α)
    (hfP : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ m, ∀ b ∈ S,
      selfDualFieldStrength (M.frame a) (A₁ a) x m (.inr b) = selfDualFieldStrength (M.frame a) (A a) x m (.inr b)) :
    ∃ g, B.IsGaugeTransformation g ∧ (∀ a x, (g a x).1 = 1 ∧ ∀ b, b ∉ S → (g a x).2 b = 1) ∧
      ∀ a, ∀ x ∈ 𝒜.chartTarget a, A₁ a x = gaugeTransform (M.frame a) (g a) (A a) x := by
  classical
  have hex : ∀ b, ∃ u : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u ∧ (b ∈ S → ∀ a, ∀ x ∈ 𝒜.chartTarget a,
      covariantDeriv (M.frame a) 0 (𝒜.localize u a) x = circleFactorProjection b (A₁ a x - A a x)) := by
    intro b
    by_cases hb : b ∈ S
    · obtain ⟨u, hu, hdu⟩ := exists_smooth_deriv_eq_circleFactorProjection_sub M hP hT hA hA₁ b (fun a x hx m => hfP a x hx m b hb)
      exact ⟨u, hu, fun _ => hdu⟩
    · exact ⟨fun _ => 0, contMDiff_const, fun h => absurd h hb⟩
  choose u hu hdu using hex
  have hAtl := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have hv : ∀ b a, ContDiffOn ℝ ∞ (𝒜.localize (u b) a) (𝒜.chartTarget a) := fun b => hAtl.isSmooth_localize (hu b)
  let g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s) := fun a x => ((1 : Fin r → ℍ), fun b =>
    if b ∈ S then Complex.exp (((-𝒜.localize (u b) a x : ℝ) : ℂ) * Complex.I) else 1)
  have hsm : ∀ a, ContDiffOn ℝ ∞ (g a) (𝒜.chartTarget a) := by
    intro a
    refine contDiffOn_const.prodMk (contDiffOn_pi.2 fun b => ?_)
    by_cases hb : b ∈ S
    · simp only [hb, if_true]
      exact Complex.contDiff_exp.comp_contDiffOn
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hv b a).neg).mul contDiffOn_const)
    · simp only [hb, if_false]
      exact contDiffOn_const
  have hn : ∀ a x b, ‖(g a x).2 b‖ = 1 := by
    intro a x b
    by_cases hb : b ∈ S
    · simp only [g, hb, if_true]; exact Complex.norm_exp_ofReal_mul_I _
    · simp [g, hb]
  have hg : B.IsGaugeTransformation g := by
    refine ⟨hsm, fun a x _ => (mem_unitary_iff _).2 ⟨fun f => by simp [g], hn a x⟩, fun a b x hx => ?_⟩
    have hvv : ∀ c, 𝒜.localize (u c) a x = 𝒜.localize (u c) b (𝒜.transition a b x) := fun c =>
      hAtl.isCompatible_localize (u c) a b x hx
    have : g a x = g b (𝒜.transition a b x) := by simp only [g, hvv]
    rw [this]
    exact Prod.ext (by simp [g]) (mul_comm _ _)
  refine ⟨g, hg, fun a x => ⟨rfl, fun b hb => by simp [g, hb]⟩, fun a x hx => ?_⟩
  have hdg : DifferentiableAt ℝ (g a) x := (M.frame_isSmoothOn a).differentiableAt (hsm a) hx
  refine PiLp.ext fun i => PiLp.ext fun β => ?_
  simp only [gaugeTransform]
  rw [PiLp.sub_apply, adjointAction_eq_self_of_fst_eq_one (g a x) rfl (hn a x)]
  rcases β with ⟨f, k⟩ | c
  · have hd1 : ((M.frame a).directionalDeriv i (g a) x).1 = 0 := by
      have := Frame.directionalDeriv_continuousLinearMap (e := M.frame a) (ContinuousLinearMap.fst ℝ (Fin r → ℍ) (Fin s → ℂ)) hdg i
      simp only [ContinuousLinearMap.coe_fst'] at this
      rw [← this]
      exact Frame.directionalDeriv_const _ i
    rw [hoff a x hx i _ (fun b _ => Sum.inl_ne_inr), InfinitesimalGaugeAlgebra.ofGaugeAlgebra_inl]
    have hq : imCoords (0 : ℍ) k = 0 := by fin_cases k <;> simp [imCoords]
    simp [hd1, hq]
  · have hd2 : ((M.frame a).directionalDeriv i (g a) x).2 c = (M.frame a).directionalDeriv i (fun y => (g a y).2 c) x := by
      have := Frame.directionalDeriv_continuousLinearMap (e := M.frame a) ((ContinuousLinearMap.proj c).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℍ) (Fin s → ℂ))) hdg i
      simpa using this.symm
    rw [InfinitesimalGaugeAlgebra.ofGaugeAlgebra_inr]
    simp only [Prod.snd_mul, Pi.mul_apply, Prod.snd_star, Pi.star_apply]
    rw [hd2]
    by_cases hc : c ∈ S
    · have hfun : (fun y => (g a y).2 c) =
          fun y => Complex.exp (((-𝒜.localize (u c) a y : ℝ) : ℂ) * Complex.I) := by
        funext y; simp [g, hc]
      have hdv : DifferentiableAt ℝ (𝒜.localize (u c) a) x := (M.frame_isSmoothOn a).differentiableAt (hv c a) hx
      rw [hfun, directionalDeriv_cexp_neg_mul_I hdv]
      have h1 := congrArg (fun w : CotangentTensor ℝ => w i) (hdu c hc a x hx)
      simp only [covariantDeriv_apply, covariantDerivAlong, Pi.zero_apply, ContinuousLinearMap.zero_apply, add_zero,
        circleFactorProjection_apply, PiLp.sub_apply] at h1
      have hgc : (g a x).2 c = Complex.exp (((-𝒜.localize (u c) a x : ℝ) : ℂ) * Complex.I) := by
        simp [g, hc]
      rw [hgc]
      have hns : Complex.exp (((-𝒜.localize (u c) a x : ℝ) : ℂ) * Complex.I) *
          star (Complex.exp (((-𝒜.localize (u c) a x : ℝ) : ℂ) * Complex.I)) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.norm_exp_ofReal_mul_I]; simp
      have : Complex.exp (((-𝒜.localize (u c) a x : ℝ) : ℂ) * Complex.I) *
          (((-(M.frame a).directionalDeriv i (𝒜.localize (u c) a) x : ℝ) : ℂ) * Complex.I) *
          star (Complex.exp (((-𝒜.localize (u c) a x : ℝ) : ℂ) * Complex.I)) =
          ((-(M.frame a).directionalDeriv i (𝒜.localize (u c) a) x : ℝ) : ℂ) * Complex.I := by
        rw [mul_comm (Complex.exp _), mul_assoc, hns, mul_one]
      rw [this]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      linarith
    · have hfun : (fun y => (g a y).2 c) = fun _ => 1 := by funext y; simp [g, hc]
      rw [hfun, Frame.directionalDeriv_const, zero_mul, Complex.zero_im, sub_zero]
      exact hoff a x hx i _ (fun b hb h => hc (Sum.inr_injective h ▸ hb))

end
end CircleFactorFlatness
end MonopoleEquations
