import MonopoleEquations.ThickenedFiniteIndexSystems.SurjectivityNearCompactSet
open scoped Topology ContDiff
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace SurjectiveThickeningExistence
open ParametrizedGaugeSystem

theorem exists_sup_span_eq_top_of_finiteDimensional_coker {X Y L' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup L'] [NormedSpace ℝ L'] (D : X →L[ℝ] Y) (δ : X →L[ℝ] L')
    (hF : FiniteDimensional ℝ ((Y × L') ⧸ (D.prod δ).range)) :
    ∃ (m : ℕ) (y : Fin m → Y), D.range ⊔ Submodule.span ℝ (Set.range y) = ⊤ := by
  set φ : Y →ₗ[ℝ] (Y × L') ⧸ (D.prod δ).range :=
    ((D.prod δ).range).mkQ ∘ₗ LinearMap.inl ℝ Y L' with hφ
  set b := Module.finBasis ℝ (LinearMap.range φ)
  have hb : ∀ j, ∃ y, φ y = b j := fun j => LinearMap.mem_range.1 (b j).2
  choose y hy using hb
  refine ⟨_, y, eq_top_iff.2 fun y' _ => ?_⟩
  have hsp : (⟨φ y', LinearMap.mem_range_self φ y'⟩ : LinearMap.range φ) ∈
      Submodule.span ℝ (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hsp
  have hc' : φ y' = φ (∑ j, c j • y j) := by
    have h1 := congrArg Subtype.val hc
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
    rw [map_sum]; simp only [map_smul, hy]; exact h1.symm
  have hmem : (y' - ∑ j, c j • y j, (0:L')) ∈ (D.prod δ).range := by
    have h0 : φ (y' - ∑ j, c j • y j) = 0 := by rw [map_sub, hc', sub_self]
    exact (Submodule.Quotient.mk_eq_zero _).1 h0
  obtain ⟨h, hh⟩ := hmem
  have hD : D h = y' - ∑ j, c j • y j := congrArg Prod.fst hh
  have e : y' = D h + ∑ j, c j • y j := by rw [hD]; abel
  rw [e]
  exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨h, rfl⟩) (Submodule.mem_sup_right
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]

theorem surjective_trivialThickening_linearizedEquation_iff (𝒢 : ParametrizedGaugeSystem X Y L L' G) {N : ℕ} (σ : Fin N → ℝ → X → Y) (O : Set (ℝ × X))
    (ε t : ℝ) (x : X) (hF : DifferentiableAt ℝ (𝒢.fieldEquation t) x) (hσ : ∀ i, DifferentiableAt ℝ (σ i t) x) :
    Function.Surjective ((𝒢.trivialThickening σ O ε).linearizedEquation t (x, 0)) ↔
      (𝒢.linearizedEquation t x).range ⊔ Submodule.span ℝ (Set.range fun i => σ i t x) = ⊤ := by
  constructor
  · intro hs
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨⟨h, μ⟩, hy⟩ := hs y
    rw [trivialThickening_linearizedEquation_zero 𝒢 σ O ε t x hF hσ] at hy
    rw [← hy]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨h, rfl⟩) (Submodule.mem_sup_right
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
  · intro hsp y
    have hy : y ∈ (𝒢.linearizedEquation t x).range ⊔ Submodule.span ℝ (Set.range fun i => σ i t x) := by
      rw [hsp]; exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨h, rfl⟩ := LinearMap.mem_range.1 ha
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hb
    refine ⟨(h, WithLp.toLp 2 (fun i => -c i)), ?_⟩
    rw [trivialThickening_linearizedEquation_zero 𝒢 σ O ε t x hF hσ]
    simp [sub_eq_add_neg]

theorem isEquivariantPerturbation_mono {𝒢 : ParametrizedGaugeSystem X Y L L' G} {O O' : Set (ℝ × X)} {σ : ℝ → X → Y} (h : 𝒢.IsEquivariantPerturbation O σ)
    (hs : O' ⊆ O) : 𝒢.IsEquivariantPerturbation O' σ :=
  ⟨h.contDiffOn.mono hs, fun t x g hx => h.apply_action_eq t x g (hs hx), fun t x hx => h.isFiniteRankLimit_fderiv t x (hs hx)⟩

theorem isEquivariantPerturbation_zero (𝒢 : ParametrizedGaugeSystem X Y L L' G) (O : Set (ℝ × X)) : 𝒢.IsEquivariantPerturbation O (fun _ _ => 0) := by
  refine ⟨contDiffOn_const, fun t x g _ => (map_zero _).symm, fun t x _ => ?_⟩
  have h0 : fderiv ℝ (fun _ : X => (0 : Y)) x = 0 := fderiv_const_apply 0
  rw [h0]
  apply subset_closure
  show FiniteDimensional ℝ (LinearMap.range ((0 : X →L[ℝ] Y) : X →ₗ[ℝ] Y))
  rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
  infer_instance

theorem exists_localized_perturbations_sup_span_eq_top [Fact ExistsEquivariantCutoffPerturbation] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hV : 𝒢.IsAdmissible) (hA : 𝒢.AdmitsCutoffPerturbation) (z : ℝ × X)
    (hz : z ∈ 𝒢.zeroSet) (N₀ : Set (ℝ × X)) (hN₀ : N₀ ∈ 𝓝 z) :
    ∃ (m : ℕ) (τ : Fin m → ℝ → X → Y) (O : Set (ℝ × X)), 𝒢.IsOpenInvariant O ∧ O ⊆ 𝒢.domain ∧ 𝒢.zeroSet ⊆ O ∧
      (∀ j, 𝒢.IsEquivariantPerturbation O (τ j)) ∧ (∀ j, ∀ w ∈ O, τ j w.1 w.2 ≠ 0 → ∃ g, (w.1, 𝒢.action w.1 g w.2) ∈ N₀) ∧
      (𝒢.linearizedEquation z.1 z.2).range ⊔ Submodule.span ℝ (Set.range fun j => τ j z.1 z.2) = ⊤ := by
  obtain ⟨m, y, hy⟩ := exists_sup_span_eq_top_of_finiteDimensional_coker (𝒢.linearizedEquation z.1 z.2) (𝒢.gaugeFixing z.1 z.2) (hV.isFiniteIndex_deformationOperator z.1 z.2 hz.1).finiteDimensional_cokernel
  have hc := fun j => (Fact.out : ExistsEquivariantCutoffPerturbation) X Y L L' G 𝒢 hV hA z hz N₀ hN₀ (y j)
  choose τ O hO hOΩ hZ hP hval hsupp using hc
  refine ⟨m, τ, 𝒢.domain ∩ ⋂ j, O j,
    ⟨hV.isOpen_domain.inter (isOpen_iInter_of_finite fun j => (hO j).1), ?_⟩, inter_subset_left, ?_, ?_, ?_, ?_⟩
  · rintro t x g ⟨h1, h2⟩
    exact ⟨hV.act_mem_domain t x g h1, mem_iInter.2 fun j => (hO j).2 t x g (mem_iInter.1 h2 j)⟩
  · intro w hw; exact ⟨hw.1, mem_iInter.2 fun j => hZ j hw⟩
  · intro j; exact isEquivariantPerturbation_mono (hP j) (fun w hw => mem_iInter.1 hw.2 j)
  · intro j w hw; exact hsupp j w (mem_iInter.1 hw.2 j)
  · have e : (fun j => τ j z.1 z.2) = y := funext hval
    rw [e]; exact hy

def submersiveLocus (𝒢 : ParametrizedGaugeSystem X Y L L' G) {N : ℕ} (σ : Fin N → ℝ → X → Y) (O : Set (ℝ × X)) :
    Set (ℝ × (X × RealCoordinateSpace N)) :=
  {w | w ∈ (𝒢.trivialThickening σ O 1).domain ∧ Function.Surjective ((𝒢.trivialThickening σ O 1).linearizedEquation w.1 w.2)}

theorem surjective_linearizedEquation_action_of_surjective [Fact OrbitDirectionsEquivariant] (𝒮 : ParametrizedGaugeSystem X Y L L' G) (hV : 𝒮.IsAdmissible) {t : ℝ} {x : X}
    (hx : (t, x) ∈ 𝒮.domain) (g : G) (hs : Function.Surjective (𝒮.linearizedEquation t x)) :
    Function.Surjective (𝒮.linearizedEquation t (𝒮.action t g x)) := by
  have hT := (((Fact.out : OrbitDirectionsEquivariant) X Y L L' G 𝒮 hV).2.2.2.2 t x hx).2 g |>.2
  have key : ∀ v, 𝒮.linearizedEquation t (𝒮.action t g x) v = 𝒮.equationAction g (𝒮.linearizedEquation t x ((𝒮.configurationAction g).symm v)) := by
    intro v
    have h1 := congrArg (fun A : X →L[ℝ] Y × L' => (A v).1) hT
    simpa [ParametrizedGaugeSystem.deformationOperator, conjugate] using h1
  intro y
  obtain ⟨u, hu⟩ := hs ((𝒮.equationAction g).symm y)
  refine ⟨𝒮.configurationAction g u, ?_⟩
  rw [key]; simp [hu]

end SurjectiveThickeningExistence
end MonopoleEquations
