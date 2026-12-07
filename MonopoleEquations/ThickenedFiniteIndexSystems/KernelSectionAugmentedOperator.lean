import MonopoleEquations.ThickenedFiniteIndexSystems.EquivariantKernelSection
import MonopoleEquations.ThickenedFiniteIndexSystems.SurjectivityNearCompactSet
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace KernelSectionSpanning
open ParametrizedGaugeSystem EquivariantKernelBundle

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def linearCombinationCLM {m : ℕ} (w : Fin m → Y) : RealCoordinateSpace m →L[ℝ] Y :=
  ∑ j, (EuclideanSpace.proj j : RealCoordinateSpace m →L[ℝ] ℝ).smulRight (w j)

theorem linearCombinationCLM_apply {m : ℕ} (w : Fin m → Y) (l : RealCoordinateSpace m) : linearCombinationCLM w l = ∑ j, l j • w j := by
  simp [linearCombinationCLM]

def augmentedOperator {m : ℕ} (D : X →L[ℝ] Y) (w : Fin m → Y) : X × RealCoordinateSpace m →L[ℝ] Y :=
  D ∘L ContinuousLinearMap.fst ℝ X (RealCoordinateSpace m) - linearCombinationCLM w ∘L ContinuousLinearMap.snd ℝ X (RealCoordinateSpace m)

theorem augmentedOperator_apply {m : ℕ} (D : X →L[ℝ] Y) (w : Fin m → Y) (v : X) (l : RealCoordinateSpace m) :
    augmentedOperator D w (v, l) = D v - ∑ j, l j • w j := by
  simp [augmentedOperator, linearCombinationCLM_apply]

theorem augmentedOperator_surjective_iff {m : ℕ} (D : X →L[ℝ] Y) (w : Fin m → Y) :
    Function.Surjective (augmentedOperator D w) ↔ ∀ y, ∃ (v : X) (l : RealCoordinateSpace m), D v - ∑ i, l i • w i = y := by
  constructor
  · intro h y
    obtain ⟨p, hp⟩ := h y
    exact ⟨p.1, p.2, by rw [← augmentedOperator_apply]; exact hp⟩
  · intro h y
    obtain ⟨v, l, hl⟩ := h y
    exact ⟨(v, l), by rw [augmentedOperator_apply]; exact hl⟩

theorem exists_sub_sum_eq_iff_range_sup_span_eq_top {m : ℕ} (D : X →L[ℝ] Y) (w : Fin m → Y) :
    (∀ y, ∃ (v : X) (l : RealCoordinateSpace m), D v - ∑ i, l i • w i = y) ↔
      D.range ⊔ Submodule.span ℝ (Set.range w) = ⊤ := by
  constructor
  · intro hs
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨h, μ, hy⟩ := hs y
    rw [← hy]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨h, rfl⟩) (Submodule.mem_sup_right
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
  · intro hsp y
    have hy : y ∈ D.range ⊔ Submodule.span ℝ (Set.range w) := by
      rw [hsp]; exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨h, rfl⟩ := LinearMap.mem_range.1 ha
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hb
    refine ⟨h, WithLp.toLp 2 (fun i => -c i), ?_⟩
    simp [sub_eq_add_neg]

theorem continuousAt_linearCombinationCLM {P : Type} [TopologicalSpace P] {m : ℕ} {w : P → Fin m → Y} {p : P}
    (h : ∀ j, ContinuousAt (fun q => w q j) p) : ContinuousAt (fun q => linearCombinationCLM (w q)) p := by
  have hj : ∀ j, ContinuousAt (fun q => (EuclideanSpace.proj j : RealCoordinateSpace m →L[ℝ] ℝ).smulRight (w q j)) p := by
    intro j
    have e : (fun q => (EuclideanSpace.proj j : RealCoordinateSpace m →L[ℝ] ℝ).smulRight (w q j)) =
        fun q => ContinuousLinearMap.smulRightL ℝ (RealCoordinateSpace m) Y (EuclideanSpace.proj j) (w q j) := by
      funext q; ext l; simp
    rw [e]
    exact (ContinuousLinearMap.smulRightL ℝ (RealCoordinateSpace m) Y (EuclideanSpace.proj j)).continuous.continuousAt.comp (h j)
  unfold linearCombinationCLM
  exact tendsto_finsetSum _ fun j _ => hj j

theorem continuousAt_augmentedOperator {P : Type} [TopologicalSpace P] {m : ℕ} {D : P → X →L[ℝ] Y} {w : P → Fin m → Y}
    {p : P} (hD : ContinuousAt D p) (h : ∀ j, ContinuousAt (fun q => w q j) p) :
    ContinuousAt (fun q => augmentedOperator (D q) (w q)) p := by
  unfold augmentedOperator
  exact (hD.clm_comp continuousAt_const).sub ((continuousAt_linearCombinationCLM h).clm_comp continuousAt_const)

end

variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace H]

theorem isEquivariantKernelSection_of_subset {Θ : EquivariantKernelBundle X Y G Λ H} {𝒢 : ParametrizedGaugeSystem X Y L L' G} {O O' : Set (ℝ × X)} {τ : ℝ → X → Λ}
    (h : Θ.IsEquivariantKernelSection 𝒢 O τ) (hO' : 𝒢.IsOpenInvariant O') (hs : O' ⊆ O) : Θ.IsEquivariantKernelSection 𝒢 O' τ :=
  ⟨hO', hs.trans h.subset_domain, h.contDiffOn.mono hs, fun t x g hx => h.map_action t x g (hs hx),
    fun t x hx => h.kernelOperator_apply_eq_zero t x (hs hx)⟩

theorem linearizedEquation_action_apply [Fact OrbitDirectionsEquivariant] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hV : 𝒢.IsAdmissible) {t : ℝ} {x : X}
    (hx : (t, x) ∈ 𝒢.domain) (g : G) (v : X) :
    𝒢.linearizedEquation t (𝒢.action t g x) v = 𝒢.equationAction g (𝒢.linearizedEquation t x ((𝒢.configurationAction g).symm v)) := by
  have hT := (((Fact.out : OrbitDirectionsEquivariant) X Y L L' G 𝒢 hV).2.2.2.2 t x hx).2 g |>.2
  have h1 := congrArg (fun A : X →L[ℝ] Y × L' => (A v).1) hT
  simpa [ParametrizedGaugeSystem.deformationOperator, conjugate] using h1

theorem forall_exists_sub_sum_eq_action [Fact OrbitDirectionsEquivariant] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hV : 𝒢.IsAdmissible) (Θ : EquivariantKernelBundle X Y G Λ H) {r : ℕ}
    (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) {O : Set (ℝ × X)} {M : ℕ} {τ : Fin M → ℝ → X → Λ}
    (hτ : ∀ i, Θ.IsEquivariantKernelSection 𝒢 O (τ i)) (hOΘ : O ⊆ Θ.domain) {a : ℝ} {x : X} (hx : (a, x) ∈ O) (g : G)
    (h : ∀ y, ∃ (v : X) (l : RealCoordinateSpace M), 𝒢.linearizedEquation a x v - ∑ i, l i • Θ.perturbation a x (τ i a x) = y) :
    ∀ y, ∃ (v : X) (l : RealCoordinateSpace M), 𝒢.linearizedEquation a (𝒢.action a g x) v -
      ∑ i, l i • Θ.perturbation a (𝒢.action a g x) (τ i a (𝒢.action a g x)) = y := by
  have hΘx : (a, x) ∈ Θ.domain := hOΘ hx
  have hΩ : (a, x) ∈ 𝒢.domain := hΘ.domain_subset hΘx
  have hw : ∀ i, Θ.perturbation a (𝒢.action a g x) (τ i a (𝒢.action a g x)) = 𝒢.equationAction g (Θ.perturbation a x (τ i a x)) := by
    intro i
    rw [(hτ i).map_action a x g hx, hΘ.perturbation_equivariant a x g _ hΘx]
  intro y
  obtain ⟨v, l, hl⟩ := h ((𝒢.equationAction g).symm y)
  refine ⟨𝒢.configurationAction g v, l, ?_⟩
  simp only [hw, linearizedEquation_action_apply 𝒢 hV hΩ, ContinuousLinearEquiv.symm_apply_apply]
  calc 𝒢.equationAction g (𝒢.linearizedEquation a x v) - ∑ i, l i • 𝒢.equationAction g (Θ.perturbation a x (τ i a x))
      = 𝒢.equationAction g (𝒢.linearizedEquation a x v - ∑ i, l i • Θ.perturbation a x (τ i a x)) := by
        simp [map_sub, map_sum, map_smul]
    _ = y := by rw [hl]; simp

end KernelSectionSpanning
end MonopoleEquations
