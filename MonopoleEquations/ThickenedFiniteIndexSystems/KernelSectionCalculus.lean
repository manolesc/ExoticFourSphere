import MonopoleEquations.ThickenedFiniteIndexSystems.EquivariantKernelSection
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace KernelSectionDerivative

section
variable {X Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem differentiableAt_comp_prodMk_of_contDiffOn {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℝ × X → A}
    {O : Set (ℝ × X)} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) {t : ℝ} {x : X} (h : (t, x) ∈ O) :
    DifferentiableAt ℝ (fun y => f (t, y)) x := by
  have h1 : DifferentiableAt ℝ f (t, x) :=
    (hf.contDiffAt (hO.mem_nhds h)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun y : X => (t, y)) x :=
    (differentiableAt_const t).prodMk differentiableAt_id
  exact DifferentiableAt.comp x h1 h2

theorem fderiv_clm_apply_eq_add {A : X → Λ →L[ℝ] H} {u : X → Λ} {x : X} (hA : DifferentiableAt ℝ A x)
    (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ (fun y => A y (u y)) x = fderiv ℝ (fun y => A y (u x)) x + A x ∘L fderiv ℝ u x := by
  have h1 := (hA.hasFDerivAt.clm_apply hu.hasFDerivAt).fderiv
  have h2 := (hA.hasFDerivAt.clm_apply (hasFDerivAt_const (u x) x)).fderiv
  rw [h1, h2]
  simp [add_comm]

theorem isFiniteIndex_of_surjective {T : Λ →L[ℝ] H} (hs : Function.Surjective T)
    (hk : FiniteDimensional ℝ T.ker) : IsFiniteIndex T := by
  have hr : T.range = ⊤ := LinearMap.range_eq_top.2 hs
  refine ⟨hk, ?_, ?_⟩
  · rw [hr]; exact isClosed_univ
  · rw [hr]; infer_instance

theorem isFiniteRankLimit_neg [Fact ApproximableIsClosedIdeal] {K : X →L[ℝ] Λ} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (-K) := by
  have := ((Fact.out : ApproximableIsClosedIdeal) X Λ Λ).2.2.1 (-1) K h
  simpa using this

theorem isFiniteRankLimit_fderiv_of_apply_eq_zero [Fact ApproximableIsClosedIdeal] [Fact FiniteIndexParametrixCriterion] {A : X → Λ →L[ℝ] H} {u : X → Λ} {x : X}
    (hA : DifferentiableAt ℝ A x) (hu : DifferentiableAt ℝ u x)
    (h0 : ∀ᶠ y in 𝓝 x, A y (u y) = 0) (hs : Function.Surjective (A x))
    (hk : FiniteDimensional ℝ (A x).ker) (hc : IsFiniteRankLimit (fderiv ℝ (fun y => A y (u x)) x)) :
    IsFiniteRankLimit (fderiv ℝ u x) := by
  have hI := (Fact.out : ApproximableIsClosedIdeal) X H Λ
  have hI' := (Fact.out : ApproximableIsClosedIdeal) X Λ Λ
  have hI'' := (Fact.out : ApproximableIsClosedIdeal) Λ Λ Λ
  obtain ⟨S, hS, -, -⟩ := ((Fact.out : FiniteIndexParametrixCriterion) Λ H (A x)).1 (isFiniteIndex_of_surjective hs hk)
  have hz : fderiv ℝ (fun y => A y (u y)) x = 0 := by
    have : (fun y => A y (u y)) =ᶠ[𝓝 x] fun _ => (0 : H) := h0
    rw [this.fderiv_eq]; simp
  rw [fderiv_clm_apply_eq_add hA hu] at hz
  have hAD : A x ∘L fderiv ℝ u x = -fderiv ℝ (fun y => A y (u x)) x :=
    eq_neg_of_add_eq_zero_right hz
  have h1 : IsFiniteRankLimit (S ∘L (A x ∘L fderiv ℝ u x)) := by
    rw [hAD]; exact hI.2.2.2.2.1 _ S (isFiniteRankLimit_neg hc)
  have h2 : IsFiniteRankLimit ((S ∘L A x - 1) ∘L fderiv ℝ u x) :=
    hI'.2.2.2.2.2.1 _ _ (hI''.1 _ hS)
  have h3 := hI'.2.1 _ _ h1 (isFiniteRankLimit_neg h2)
  convert h3 using 1
  ext v
  simp
end

section
variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [Group G]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {Θ : EquivariantKernelBundle X Y G Λ H} {𝒢 : ParametrizedGaugeSystem X Y L L' G} {r : ℕ}

theorem isFiniteRankLimit_fderiv_of_isEquivariantKernelSection [Fact ApproximableIsClosedIdeal] [Fact FiniteIndexParametrixCriterion] (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) {O : Set (ℝ × X)}
    {τ : ℝ → X → Λ} (h : Θ.IsEquivariantKernelSection 𝒢 O τ) {t : ℝ} {x : X} (hx : (t, x) ∈ O) :
    IsFiniteRankLimit (fderiv ℝ (τ t) x) := by
  have hxΘ := h.subset_domain hx
  have hP : DifferentiableAt ℝ (Θ.kernelOperator t) x := differentiableAt_comp_prodMk_of_contDiffOn hΘ.isOpen_domain hΘ.contDiffOn_kernelOperator hxΘ
  have hτ : DifferentiableAt ℝ (τ t) x := differentiableAt_comp_prodMk_of_contDiffOn h.isOpenInvariant.1 h.contDiffOn hx
  have hOt : ∀ᶠ y in 𝓝 x, (t, y) ∈ O :=
    (Continuous.prodMk_right t).continuousAt.eventually_mem (h.isOpenInvariant.1.mem_nhds hx)
  obtain ⟨hs, hk, -⟩ := hΘ.surjective_kernelOperator_and_finrank_ker t x hxΘ
  exact isFiniteRankLimit_fderiv_of_apply_eq_zero hP hτ (hOt.mono fun y hy => h.kernelOperator_apply_eq_zero t y hy) hs hk (hΘ.isFiniteRankLimit_perturbation_and_fderiv t x _ hxΘ).2.2

theorem isFiniteRankLimit_fderiv_perturbation_apply [Fact ApproximableIsClosedIdeal] [Fact FiniteIndexParametrixCriterion] (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) {O : Set (ℝ × X)}
    {τ : ℝ → X → Λ} (h : Θ.IsEquivariantKernelSection 𝒢 O τ) {t : ℝ} {x : X} (hx : (t, x) ∈ O) :
    IsFiniteRankLimit (fderiv ℝ (fun y => Θ.perturbation t y (τ t y)) x) := by
  have hxΘ := h.subset_domain hx
  have hev : DifferentiableAt ℝ (Θ.perturbation t) x := differentiableAt_comp_prodMk_of_contDiffOn hΘ.isOpen_domain hΘ.contDiffOn_perturbation hxΘ
  have hτ : DifferentiableAt ℝ (τ t) x := differentiableAt_comp_prodMk_of_contDiffOn h.isOpenInvariant.1 h.contDiffOn hx
  rw [fderiv_clm_apply_eq_add hev hτ]
  exact ((Fact.out : ApproximableIsClosedIdeal) X Y Y).2.1 _ _ (hΘ.isFiniteRankLimit_perturbation_and_fderiv t x _ hxΘ).2.1
    (((Fact.out : ApproximableIsClosedIdeal) X Λ Y).2.2.2.2.2.1 _ _ (hΘ.isFiniteRankLimit_perturbation_and_fderiv t x (τ t x) hxΘ).1)

theorem isEquivariantPerturbation_perturbation_apply [Fact ApproximableIsClosedIdeal] [Fact FiniteIndexParametrixCriterion] (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) {O : Set (ℝ × X)}
    {τ : ℝ → X → Λ} (h : Θ.IsEquivariantKernelSection 𝒢 O τ) : 𝒢.IsEquivariantPerturbation O (fun t x => Θ.perturbation t x (τ t x)) where
  contDiffOn := (hΘ.contDiffOn_perturbation.mono h.subset_domain).clm_apply h.contDiffOn
  apply_action_eq t x g hx := by
    show Θ.perturbation t (𝒢.action t g x) (τ t (𝒢.action t g x)) = _
    rw [h.map_action t x g hx, hΘ.perturbation_equivariant t x g _ (h.subset_domain hx)]
  isFiniteRankLimit_fderiv t x hx := isFiniteRankLimit_fderiv_perturbation_apply hΘ h hx

theorem isEquivariantPerturbation_neg_perturbation_apply [Fact ApproximableIsClosedIdeal] [Fact FiniteIndexParametrixCriterion] (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) {O : Set (ℝ × X)}
    {τ : ℝ → X → Λ} (h : Θ.IsEquivariantKernelSection 𝒢 O τ) : 𝒢.IsEquivariantPerturbation O (fun t x => -Θ.perturbation t x (τ t x)) where
  contDiffOn := ((hΘ.contDiffOn_perturbation.mono h.subset_domain).clm_apply h.contDiffOn).neg
  apply_action_eq t x g hx := by
    show -Θ.perturbation t (𝒢.action t g x) (τ t (𝒢.action t g x)) = _
    rw [h.map_action t x g hx, hΘ.perturbation_equivariant t x g _ (h.subset_domain hx), map_neg]
  isFiniteRankLimit_fderiv t x hx := by
    have hd : fderiv ℝ (fun y => -Θ.perturbation t y (τ t y)) x =
        -fderiv ℝ (fun y => Θ.perturbation t y (τ t y)) x := fderiv_fun_neg
    show IsFiniteRankLimit (fderiv ℝ (fun y => -Θ.perturbation t y (τ t y)) x)
    rw [hd]
    exact isFiniteRankLimit_neg (isFiniteRankLimit_fderiv_perturbation_apply hΘ h hx)

theorem isEquivariantKernelSection_mono {O O' : Set (ℝ × X)} {τ : ℝ → X → Λ} (h : Θ.IsEquivariantKernelSection 𝒢 O τ)
    (ho : 𝒢.IsOpenInvariant O') (hs : O' ⊆ O) : Θ.IsEquivariantKernelSection 𝒢 O' τ where
  isOpenInvariant := ho
  subset_domain := hs.trans h.subset_domain
  contDiffOn := h.contDiffOn.mono hs
  map_action t x g hx := h.map_action t x g (hs hx)
  kernelOperator_apply_eq_zero t x hx := h.kernelOperator_apply_eq_zero t x (hs hx)

theorem isEquivariantKernelSection_sum_smul {O : Set (ℝ × X)} {M : ℕ} {τ : Fin M → ℝ → X → Λ} (l : RealCoordinateSpace M)
    (ho : 𝒢.IsOpenInvariant O) (hs : O ⊆ Θ.domain) (h : ∀ i, Θ.IsEquivariantKernelSection 𝒢 O (τ i)) :
    Θ.IsEquivariantKernelSection 𝒢 O fun t x => ∑ i, l i • τ i t x where
  isOpenInvariant := ho
  subset_domain := hs
  contDiffOn := ContDiffOn.sum fun i _ => contDiffOn_const.smul (h i).contDiffOn
  map_action t x g hx := by
    simp only [map_sum, map_smul, (h _).map_action t x g hx]
  kernelOperator_apply_eq_zero t x hx := by
    simp only [map_sum, map_smul, (h _).kernelOperator_apply_eq_zero t x hx, smul_zero, Finset.sum_const_zero]
end
end KernelSectionDerivative
open KernelSectionDerivative

theorem kernelSectionCalculus_holds [Fact ApproximableIsClosedIdeal] [Fact FiniteIndexParametrixCriterion] : KernelSectionCalculus := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 _ Λ H _ _ _ _ _ _ Θ r hΘ O
  exact ⟨fun τ h => ⟨isEquivariantPerturbation_perturbation_apply hΘ h, isEquivariantPerturbation_neg_perturbation_apply hΘ h, fun t x hx => isFiniteRankLimit_fderiv_of_isEquivariantKernelSection hΘ h hx,
    fun O' ho hs => isEquivariantKernelSection_mono h ho hs⟩, fun M τ l ho hs h => isEquivariantKernelSection_sum_smul l ho hs h⟩

instance instFactKernelSectionCalculus [Fact ApproximableIsClosedIdeal] [Fact FiniteIndexParametrixCriterion] : Fact KernelSectionCalculus :=
  ⟨kernelSectionCalculus_holds⟩
end MonopoleEquations
