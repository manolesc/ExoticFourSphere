import MonopoleEquations.ProductDecompositionDegree.PassiveActionExtensionBasic
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PassiveActionComplexLinearity

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem pairing_eq_of_extendsLocalOperator_orthogonal [Fact ContinuousExtensionProperties] {κ : TransitionCocycle 𝒜 W} (σ : InnerProductScale κ.smoothSections) (G : OrthonormalFrameMetric 𝒜) (j : ℕ)
    (p : σ.CompletedLevel j →L[ℝ] σ.CompletedLevel j →L[ℝ] ℝ) (hp : ExtendsScaledL2Inner G σ j j 1 p) (T : σ.CompletedLevel j → σ.CompletedLevel j) (hT : Continuous T)
    (L : 𝒜.LocalFamily (W →L[ℝ] W)) (hL : ExtendsLocalOperator σ σ j j (fun u b x => L b x (u b x)) T)
    (horth : ∀ b, ∀ x ∈ 𝒜.chartTarget b, ∀ v v', ⟪L b x v, L b x v'⟫ = ⟪v, v'⟫) (x y : σ.CompletedLevel j) :
    p (T x) (T y) = p x y := by
  have hsm : ∀ u v : κ.smoothSections, p (T (σ.toCompletedLevel j u)) (T (σ.toCompletedLevel j v)) = p (σ.toCompletedLevel j u) (σ.toCompletedLevel j v) := by
    intro u v
    obtain ⟨u', hu', hTu⟩ := hL u
    obtain ⟨v', hv', hTv⟩ := hL v
    rw [hTu, hTv, hp, hp]
    congr 1
    apply PassiveActionComplexLinearity.integral_congr_of_eqOn
    intro b x hx
    simp only
    rw [hu' b hx, hv' b hx, horth b x hx]
  have h1 : ∀ (u : κ.smoothSections) (y : σ.CompletedLevel j), p (T (σ.toCompletedLevel j u)) (T y) = p (σ.toCompletedLevel j u) y := by
    intro u
    have := (denseRange_toCompletedLevel σ j).equalizer (g := fun y => p (T (σ.toCompletedLevel j u)) (T y)) (h := fun y => p (σ.toCompletedLevel j u) y)
      ((p (T (σ.toCompletedLevel j u))).continuous.comp hT) (p (σ.toCompletedLevel j u)).continuous (funext fun v => hsm u v)
    exact fun y => congrFun this y
  have := (denseRange_toCompletedLevel σ j).equalizer (g := fun x => p (T x) (T y)) (h := fun x => p x y)
    ((p.continuous.comp hT).clm_apply (hT.comp continuous_const) |>.congr fun _ => rfl)
    (p.continuous.clm_apply continuous_const) (funext fun u => h1 u y)
  exact congrFun this x

end

section
variable {r s : ℕ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {𝒜 : FiniteAtlas X}
  {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B} {𝒮 : B.ScaledSystem}
  {X₁ Xb : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup Xb] [NormedSpace ℝ Xb]

theorem inner_groupAction_of_mem_unitary {Q : QuaternionicRepresentation r s W} (hQ : Q.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (v v' : W) :
    ⟪Q.groupAction g v, Q.groupAction g v'⟫ = ⟪v, v'⟫ := by
  have h1 : star g * g = 1 := hg.1
  have h2 : Q.groupAction (star g) (Q.groupAction g v') = v' := by
    have := congrArg (fun L : W →L[ℝ] W => L v') (hQ.groupAction_mul (star g) g)
    simpa [h1, hQ.groupAction_one] using this.symm
  rw [hQ.inner_groupAction_left, h2]

theorem toFibreAlgebra_positive_eq_groupAction [Fact FibreAlgebraOperationsContinuousLinear] (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) : (P.gaugeToFibreAlgebra g).positivePart = P.groupAction g := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h15, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  exact (h15 g _ _ _).2.2.1

theorem toFibreAlgebra_negative_eq_groupAction [Fact FibreAlgebraOperationsContinuousLinear] (hP : P.IsQuaternionicUnitary) (g : GaugeAmbientAlgebra r s) : (P.gaugeToFibreAlgebra g).negativePart = P.groupAction g := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h15, -⟩ := (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V P hP
  exact (h15 g _ _ _).2.2.2

set_option maxHeartbeats 1600000 in
theorem extendsLocalOperator_passiveConfigAction [Fact ContinuousExtensionProperties] [Fact FibreAlgebraOperationsContinuousLinear] (geo : 𝒟.IsGeometric 𝒮) (hP : P.IsQuaternionicUnitary) {κq : TransitionCocycle 𝒜 W}
    (σs : InnerProductScale κq.smoothSections) (Q : QuaternionicRepresentation r s W) (ρ' : V →L[ℝ] W) (hQ : ∀ g v, ρ' (P.groupAction g v) = Q.groupAction g (ρ' v))
    (Ya : 𝒮.configScale.CompletedLevel (7 + 1) ≃L[ℝ] (X₁ × Xb × σs.CompletedLevel (7 + 1)))
    (hsa : ∀ u, ∃ z, Ya (𝒮.configScale.toCompletedLevel (7 + 1) z) = (0, 0, σs.toCompletedLevel (7 + 1) u))
    (ha3 : ExtendsFibreMap 𝒮.configScale σs (7 + 1) (7 + 1) (fun u : ConfigurationFibre r s V => ρ' u.snd) fun z => (Ya z).2.2)
    (hB : 𝒮.algebraScale.IsBoundedBilinear 𝒮.configScale 𝒮.configScale (7 + 2) (7 + 1) (7 + 1) 𝒮.configRep)
    (w : B.fibreAlgebraCocycle.smoothSections) (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (hw : ∀ b, ∀ x ∈ 𝒜.chartTarget b, w.1 b x = P.gaugeToFibreAlgebra (h b x)) :
    ExtendsLocalOperator σs σs (7 + 1) (7 + 1) (fun u b x => Q.groupAction (h b x) (u b x))
      (fun x => (Ya (𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (7 + 2) (7 + 1) (7 + 1) 𝒮.configRep (𝒮.algebraScale.toCompletedLevel (7 + 2) w)
        (Ya.symm (0, 0, x)))).2.2) := by
  intro u
  obtain ⟨z, hz⟩ := hsa u
  have hsymm : Ya.symm (0, 0, σs.toCompletedLevel (7 + 1) u) = 𝒮.configScale.toCompletedLevel (7 + 1) z := by
    rw [← hz, ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨v₀, hv₀, hz0⟩ := ha3 z
  have hu : u = v₀ := by
    apply injective_toCompletedLevel σs (7 + 1)
    rw [← hz0]
    show _ = (Ya (𝒮.configScale.toCompletedLevel (7 + 1) z)).2.2
    rw [hz]
  obtain ⟨v, hv, hav⟩ := ha3 (𝒮.configRep w z)
  refine ⟨v, fun b x hx => ?_, ?_⟩
  · rw [hv b hx]
    show ρ' ((𝒮.configRep w z).1 b x).snd = Q.groupAction (h b x) (u.1 b x)
    rw [geo.configRep_apply w z b x hx, hu, hv₀ b hx]
    show ρ' ((w.1 b x).positivePart (z.1 b x).snd) = Q.groupAction (h b x) (ρ' (z.1 b x).snd)
    rw [hw b x hx, toFibreAlgebra_positive_eq_groupAction hP, hQ]
  · have e2 := extendBilinear_apply_toCompletedLevel 𝒮.algebraScale 𝒮.configScale 𝒮.configScale (7 + 2) (7 + 1) (7 + 1) 𝒮.configRep hB w z
    exact (congrArg (fun y => (Ya (𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (7 + 2) (7 + 1) (7 + 1) 𝒮.configRep
      (𝒮.algebraScale.toCompletedLevel (7 + 2) w) y)).2.2) hsymm).trans ((congrArg (fun y => (Ya y).2.2) e2).trans hav)

end
end PassiveActionComplexLinearity
end MonopoleEquations
