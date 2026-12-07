import MonopoleEquations.APrioriEstimates.AntiSelfDualEnergyMonotonicity
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace FibreCutoffPerturbation

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

def HasLocalDerivBounds (M : ℝ → CompatibleMetric B) (N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)) (K₀ : ℝ) (a : Fin 𝒜.numCharts) (x : RealFourSpace)
    (ρ t : ℝ) (d : ℕ) (C : ℝ) : Prop :=
  FrameBoundedOn ((M t).frame a) (ball x ρ) d C ∧
  (∀ b, ∀ j ≤ d, ∀ y ∈ ball x ρ, ∀ v : V, ‖iteratedFDeriv ℝ j (cutoffRhsAlgebraComponent N K₀ t a b) (y, v)‖ ≤ C) ∧
  (∀ j ≤ d, ∀ y ∈ ball x ρ, ∀ v : V, ‖iteratedFDeriv ℝ j (cutoffRhsFibreComponent N K₀ t a) (y, v)‖ ≤ C)

theorem HasLocalDerivBounds.mono {M : ℝ → CompatibleMetric B} {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} {K₀ : ℝ} {a : Fin 𝒜.numCharts} {x : RealFourSpace}
    {ρ t : ℝ} {d : ℕ} {C C' : ℝ} (h : HasLocalDerivBounds M N K₀ a x ρ t d C) (hC : C ≤ C') :
    HasLocalDerivBounds M N K₀ a x ρ t d C' :=
  ⟨fun y hy => ⟨(h.1 y hy).1.trans hC, fun j hj => ((h.1 y hy).2 j hj).trans hC⟩,
    fun b j hj y hy v => (h.2.1 b j hj y hy v).trans hC, fun j hj y hy v => (h.2.2 j hj y hy v).trans hC⟩

theorem exists_bound_iteratedFDeriv_cutoffRhsAlgebraComponent {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N)
    (K₀ : ℝ) (a : Fin 𝒜.numCharts) (b : Fin 3) {K : Set RealFourSpace} (hK : IsCompact K) (hKU : K ⊆ 𝒜.chartTarget a) (t₀ : ℝ) (d : ℕ) :
    ∃ C, ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ∀ j ≤ d, ∀ y ∈ K, ∀ v : V,
      ‖iteratedFDeriv ℝ j (cutoffRhsAlgebraComponent N K₀ t a b) (y, v)‖ ≤ C :=
  exists_bound_iteratedFDeriv_of_vanishing (F := fun p : ℝ × (RealFourSpace × V) => cutoffRhsAlgebraComponent N K₀ p.1 a b p.2) (isOpen_chartTarget a) (contDiffOn_cutoffRhsAlgebraComponent_jointly hN K₀ a b)
      (R := |K₀| + 1) (fun t y v h => cutoffRhsAlgebraComponent_eq_zero N K₀ t a b y v h) hK hKU t₀ d

theorem exists_bound_iteratedFDeriv_cutoffRhsFibreComponent {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N)
    (K₀ : ℝ) (a : Fin 𝒜.numCharts) {K : Set RealFourSpace} (hK : IsCompact K) (hKU : K ⊆ 𝒜.chartTarget a) (t₀ : ℝ) (d : ℕ) :
    ∃ C, ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ∀ j ≤ d, ∀ y ∈ K, ∀ v : V,
      ‖iteratedFDeriv ℝ j (cutoffRhsFibreComponent N K₀ t a) (y, v)‖ ≤ C :=
  exists_bound_iteratedFDeriv_of_vanishing (F := fun p : ℝ × (RealFourSpace × V) => cutoffRhsFibreComponent N K₀ p.1 a p.2) (isOpen_chartTarget a) (contDiffOn_cutoffRhsFibreComponent_jointly hN K₀ a)
      (R := |K₀| + 1) (fun t y v h => cutoffRhsFibreComponent_eq_zero N K₀ t a y v h) hK hKU t₀ d

theorem exists_hasLocalDerivBounds {M : ℝ → CompatibleMetric B} {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hM : CompatibleMetric.IsSmoothFamily M) (hN : IsEquivariantPointwisePerturbation B N)
    (K₀ : ℝ) (a : Fin 𝒜.numCharts) (x : RealFourSpace) (ρ : ℝ) (hcb : closedBall x ρ ⊆ 𝒜.chartTarget a) (t₀ : ℝ) (d : ℕ) :
    ∃ C, ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), HasLocalDerivBounds M N K₀ a x ρ t d C := by
  obtain ⟨C1, h1⟩ := exists_uniform_bound_frame_iteratedFDeriv hM a (isCompact_closedBall x ρ) hcb t₀ d
  have hF := fun b : Fin 3 => exists_bound_iteratedFDeriv_cutoffRhsAlgebraComponent hN K₀ a b (isCompact_closedBall x ρ) hcb t₀ d
  choose CF hCF using hF
  obtain ⟨C3, h3⟩ := exists_bound_iteratedFDeriv_cutoffRhsFibreComponent hN K₀ a (isCompact_closedBall x ρ) hcb t₀ d
  refine ⟨max (max C1 (∑ b, |CF b|)) C3, fun t ht => ?_⟩
  unfold HasLocalDerivBounds FrameBoundedOn
  refine ⟨fun y hy => ⟨?_, fun j hj => ?_⟩, fun b j hj y hy v => ?_, fun j hj y hy v => ?_⟩
  · exact (h1 t ht y (ball_subset_closedBall hy)).1.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact ((h1 t ht y (ball_subset_closedBall hy)).2 j hj).trans ((le_max_left _ _).trans (le_max_left _ _))
  · refine (hCF b t ht j hj y (ball_subset_closedBall hy) v).trans ((le_abs_self _).trans ?_)
    refine (Finset.single_le_sum (fun b _ => abs_nonneg (CF b)) (Finset.mem_univ b)).trans ?_
    exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (h3 t ht j hj y (ball_subset_closedBall hy) v).trans (le_max_right _ _)

theorem contDiffOn_cutoffRhsAlgebraComponent_slice {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) (K₀ t : ℝ) (a : Fin 𝒜.numCharts) (b : Fin 3) :
    ContDiffOn ℝ ∞ (cutoffRhsAlgebraComponent N K₀ t a b) (𝒜.chartTarget a ×ˢ univ) := by
  have h := (contDiffOn_cutoffRhsAlgebraComponent_jointly hN K₀ a b).comp ((contDiff_const (c := t)).prodMk contDiff_id).contDiffOn
    (s := 𝒜.chartTarget a ×ˢ (univ : Set V)) (fun z hz => ⟨mem_univ _, hz⟩)
  exact h.congr fun z _ => rfl

theorem contDiffOn_cutoffRhsFibreComponent_slice {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N) (K₀ t : ℝ) (a : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (cutoffRhsFibreComponent N K₀ t a) (𝒜.chartTarget a ×ˢ univ) := by
  have h := (contDiffOn_cutoffRhsFibreComponent_jointly hN K₀ a).comp ((contDiff_const (c := t)).prodMk contDiff_id).contDiffOn
    (s := 𝒜.chartTarget a ×ˢ (univ : Set V)) (fun z hz => ⟨mem_univ _, hz⟩)
  exact h.congr fun z _ => rfl

theorem isPerturbedSolution_ball_of_isPerturbedSolution (hP : P.IsQuaternionicUnitary) {M : ℝ → CompatibleMetric B} {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (hN : IsEquivariantPointwisePerturbation B N)
    {τ : GaugeFactor r s → ℝ} {t : ℝ} {c : Configuration 𝒜 r s V} {K : ℝ} (hsol : (M t).IsPerturbedSolution τ 0 (N t) c)
    (hK : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖c.matterField a x‖ ≤ K) {a : Fin 𝒜.numCharts} {x : RealFourSpace} {ρ : ℝ}
    (hcb : closedBall x ρ ⊆ 𝒜.chartTarget a) {d : ℕ} {C : ℝ} (hG : HasLocalDerivBounds M N |K| a x ρ t d C) (hKC : |K| ≤ C) :
    LocalConfiguration.IsPerturbedSolution P τ ⟨ball x ρ, (M t).frame a, c.potential a, c.matterField a⟩ (fun b => cutoffRhsAlgebraComponent N |K| t a b) (cutoffRhsFibreComponent N |K| t a) d C := by
  have hsub : ball x ρ ⊆ 𝒜.chartTarget a := ball_subset_closedBall.trans hcb
  have hΦ : ∀ y ∈ ball x ρ, ‖c.matterField a y‖ ≤ |K| := fun y hy => (hK a y (hsub hy)).trans (le_abs_self K)
  have hok : LocalConfiguration.IsSmooth (⟨ball x ρ, (M t).frame a, c.potential a, c.matterField a⟩ : LocalConfiguration r s V) :=
    ⟨⟨isOpen_ball, ((M t).frame_isSmoothOn a).contDiffOn.mono hsub, fun y hy => ((M t).frame_isSmoothOn a).isInvertible y (hsub hy)⟩,
      (hsol.1.isConnection.smooth a).mono hsub, (hsol.1.isSmoothSection.1 a).mono hsub⟩
  have hbF : ∀ b, SmoothBoundedNonlinearity (cutoffRhsAlgebraComponent N |K| t a b) (ball x ρ) d C := fun b =>
    ⟨(contDiffOn_cutoffRhsAlgebraComponent_slice hN |K| t a b).mono (prod_mono hsub subset_rfl),
      fun j hj y hy v _ => hG.2.1 b j hj y hy v⟩
  have hbD : SmoothBoundedNonlinearity (cutoffRhsFibreComponent N |K| t a) (ball x ρ) d C :=
    ⟨(contDiffOn_cutoffRhsFibreComponent_slice hN |K| t a).mono (prod_mono hsub subset_rfl),
      fun j hj y hy v _ => hG.2.2 j hj y hy v⟩
  have heF : ∀ b, ∀ y ∈ ball x ρ, P.curvatureResidual τ ((M t).frame a) (c.potential a) (c.matterField a) y b = cutoffRhsAlgebraComponent N |K| t a b (y, c.matterField a y) := by
    intro b y hy
    have h : (N t a y (c.matterField a y)).fst = P.curvatureResidual τ ((M t).frame a) (c.potential a) (c.matterField a) y - (0 : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) a y := by
      rw [← hsol.2 a y (hsub hy)]; rfl
    rw [cutoffRhsAlgebraComponent_eq_of_norm_le N t a b y (hΦ y hy), h]
    simp
  have heD : ∀ y ∈ ball x ρ, P.chiralOperator ((M t).frame a) (c.potential a) (c.matterField a) y = cutoffRhsFibreComponent N |K| t a (y, c.matterField a y) := by
    intro y hy
    have h : (N t a y (c.matterField a y)).snd = P.chiralOperator ((M t).frame a) (c.potential a) (c.matterField a) y := by
      rw [← hsol.2 a y (hsub hy)]; rfl
    rw [cutoffRhsFibreComponent_eq_of_norm_le N t a y (hΦ y hy), h]
  exact ⟨hok, hG.1, hbF, hbD, (fun b y hy g hg v => cutoffRhsAlgebraComponent_groupAction_eq_adjointAction hP hN |K| t a b y (hsub hy) g hg v),
    (fun y hy g hg v => cutoffRhsFibreComponent_groupAction_eq_groupAction hP hN |K| t a y (hsub hy) g hg v),
    (fun y hy => (hΦ y hy).trans hKC), heF, heD⟩

end FibreCutoffPerturbation
end MonopoleEquations
