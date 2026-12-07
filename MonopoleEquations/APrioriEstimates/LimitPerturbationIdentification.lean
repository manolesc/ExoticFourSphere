import MonopoleEquations.APrioriEstimates.JetConvergenceOfSmallEnergy
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace FibreCutoffPerturbation

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem gauge_localConfiguration_eq_perturbation [Fact GaugeInvarianceProperties] (hP : P.IsQuaternionicUnitary) {M : ℝ → CompatibleMetric B} {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)}
    (hN : IsEquivariantPointwisePerturbation B N) {τ : GaugeFactor r s → ℝ} {t : ℝ} {c : Configuration 𝒜 r s V} (hsol : (M t).IsPerturbedSolution τ 0 (N t) c)
    {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : B.IsGaugeTransformation g) (a : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) (b : Fin 3) :
    (((M t).localConfiguration c a).applyGaugeTransform P (g a)).curvatureResidual P τ b x = (N t a x ((((M t).localConfiguration c a).applyGaugeTransform P (g a)).spinor x)).fst b ∧
    P.chiralOperator (((M t).localConfiguration c a).applyGaugeTransform P (g a)).frame (((M t).localConfiguration c a).applyGaugeTransform P (g a)).potential (((M t).localConfiguration c a).applyGaugeTransform P (g a)).spinor x =
      (N t a x ((((M t).localConfiguration c a).applyGaugeTransform P (g a)).spinor x)).snd := by
  have hok : ((M t).localConfiguration c a).IsSmooth := ⟨(M t).frame_isSmoothOn a, hsol.1.isConnection.smooth a, hsol.1.isSmoothSection.1 a⟩
  have hu : IsSmoothUnitaryOn (g a) ((M t).localConfiguration c a).domain := ⟨hg.smooth a, hg.mem_unitary a⟩
  obtain ⟨-, hGL⟩ := (Fact.out : GaugeInvarianceProperties) r s V P τ hP ((M t).localConfiguration c a) (g a) hok hu
  obtain ⟨-, -, -, -, hη', hD', -⟩ := hGL x hx
  have hgu := hg.mem_unitary a x hx
  have h := hsol.2 a x hx
  have h1 : (N t a x (c.matterField a x)).fst = P.curvatureResidual τ ((M t).frame a) (c.potential a) (c.matterField a) x - (0 : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) a x := by
    rw [← h]; rfl
  have h2 : (N t a x (c.matterField a x)).snd = P.chiralOperator ((M t).frame a) (c.potential a) (c.matterField a) x := by
    rw [← h]; rfl
  constructor
  · rw [hη' b]
    show InfinitesimalGaugeAlgebra.adjointAction (g a x) (P.curvatureResidual τ ((M t).frame a) (c.potential a) (c.matterField a) x b) = (N t a x (P.groupAction (g a x) (c.matterField a x))).fst b
    rw [perturbation_fst_groupAction_eq_adjointAction hN t a hx hgu, h1]
    simp
  · refine hD'.trans ?_
    show P.groupAction (g a x) (P.chiralOperator ((M t).frame a) (c.potential a) (c.matterField a) x) = (N t a x (P.groupAction (g a x) (c.matterField a x))).snd
    rw [perturbation_snd_groupAction_eq_groupAction hN t a hx hgu, h2]

theorem limit_equations_eq_perturbation [Fact EquationsPassToSmoothLimit] [Fact GaugeInvarianceProperties] [Fact TendstoSmoothLocallyProperties] (hP : P.IsQuaternionicUnitary) {M : ℝ → CompatibleMetric B}
    {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) {τ : GaugeFactor r s → ℝ} (l : Ultrafilter ℕ)
    (z : ℕ → ℝ × Configuration 𝒜 r s V) (t₀ : ℝ) (hz : Tendsto (fun n => (z n).1) (l : Filter ℕ) (𝓝 t₀))
    (hsol : ∀ n, (M (z n).1).IsPerturbedSolution τ 0 (N (z n).1) (z n).2) (g : ℕ → 𝒜.LocalFamily (GaugeAmbientAlgebra r s))
    (hg : ∀ n, B.IsGaugeTransformation (g n)) (c₀ : Configuration 𝒜 r s V) (a : Fin 𝒜.numCharts)
    (hG : ConvergesAfterGauge P (l : Filter ℕ) (fun n => (M (z n).1).localConfiguration (z n).2 a) (fun n => g n a) ((M t₀).localConfiguration c₀ a)) :
    ∀ x ∈ 𝒜.chartTarget a, (WithLp.toLp 2 (P.curvatureResidual τ ((M t₀).frame a) (c₀.potential a) (c₀.matterField a) x - (0 : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) a x,
      P.chiralOperator ((M t₀).frame a) (c₀.potential a) (c₀.matterField a) x) : EquationFibre r s V) = N t₀ a x (c₀.matterField a x) := by
  intro x hx
  obtain ⟨-, hη, hD, -⟩ := (Fact.out : EquationsPassToSmoothLimit) r s V P τ hP ℕ l
    (fun n => ((M (z n).1).localConfiguration (z n).2 a).applyGaugeTransform P (g n a)) ((M t₀).localConfiguration c₀ a) hG.frame_isSmoothOn hG.tendsto_frame hG.tendsto_potential hG.tendsto_spinor
  have hΦt : Tendsto (fun n => (((M (z n).1).localConfiguration (z n).2 a).applyGaugeTransform P (g n a)).spinor x) (l : Filter ℕ)
      (𝓝 (c₀.matterField a x)) := SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally hG.tendsto_spinor x hx
  have hNt : Tendsto (fun n => N (z n).1 a x ((((M (z n).1).localConfiguration (z n).2 a).applyGaugeTransform P (g n a)).spinor x))
      (l : Filter ℕ) (𝓝 (N t₀ a x (c₀.matterField a x))) := by
    have hc : ContinuousAt (fun p : ℝ × (RealFourSpace × V) => N p.1 a p.2.1 p.2.2) (t₀, (x, c₀.matterField a x)) :=
      (contDiffOn_pointwisePerturbation hN a).continuousOn.continuousAt
        ((isOpen_univ.prod ((isOpen_chartTarget a).prod isOpen_univ)).mem_nhds ⟨mem_univ _, hx, mem_univ _⟩)
    exact hc.tendsto.comp (hz.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hΦt))
  have h1 : ∀ b, P.curvatureResidual τ ((M t₀).frame a) (c₀.potential a) (c₀.matterField a) x b = (N t₀ a x (c₀.matterField a x)).fst b := by
    intro b
    refine tendsto_nhds_unique (SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally (hη b) x hx) ?_
    have := (((piLpProj (InfinitesimalGaugeAlgebra r s) b).comp (equationFibreFst : EquationFibre r s V →L[ℝ] SelfDualTensor (InfinitesimalGaugeAlgebra r s))).continuous.tendsto _).comp hNt
    refine this.congr fun n => ?_
    exact ((gauge_localConfiguration_eq_perturbation hP hN (hsol n) (hg n) a hx b).1).symm
  have h2 : P.chiralOperator ((M t₀).frame a) (c₀.potential a) (c₀.matterField a) x = (N t₀ a x (c₀.matterField a x)).snd := by
    refine tendsto_nhds_unique (SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally hD x hx) ?_
    have := ((equationFibreSnd : EquationFibre r s V →L[ℝ] V).continuous.tendsto _).comp hNt
    refine this.congr fun n => ?_
    exact ((gauge_localConfiguration_eq_perturbation hP hN (hsol n) (hg n) a hx 0).2).symm
  refine (WithLp.ext_iff 2).2 (Prod.ext ?_ h2)
  show P.curvatureResidual τ ((M t₀).frame a) (c₀.potential a) (c₀.matterField a) x - (0 : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) a x = (N t₀ a x (c₀.matterField a x)).fst
  refine PiLp.ext fun b => ?_
  simpa using h1 b

end FibreCutoffPerturbation
end MonopoleEquations
