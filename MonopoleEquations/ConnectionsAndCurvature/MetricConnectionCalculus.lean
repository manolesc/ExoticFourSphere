import MonopoleEquations.ConnectionsAndCurvature.MetricConnectionConstructions
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace MetricConnectionSmoothSections
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
  (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {Γ : Fin 𝒜.numCharts → Connection W}

theorem isMetricConnection_cotangentTensor [Fact NaturalUnderLocalIsometry] (hκ : κ.IsMetricConnection G Γ) : (κ.cotangentTensor G).IsMetricConnection G fun a => (Γ a).cotangentTensor (G.frame a) :=
  ⟨fun a => (hκ.isMetricOn a).cotangentTensor (G.frame_isSmoothOn a),
    fun a b => ((Fact.out : NaturalUnderLocalIsometry).isParallel_cotangentTensorMap (G.frame_isLocalIsometry a b) (hκ.isParallel_pullback a b)).1⟩

theorem isMetricConnection_cotangentTensorPow [Fact NaturalUnderLocalIsometry] (hκ : κ.IsMetricConnection G Γ) (k : ℕ) :
    (κ.cotangentTensorPow G k).IsMetricConnection G fun a => (Γ a).cotangentTensorPow (G.frame a) k :=
  ⟨fun a => (hκ.isMetricOn a).cotangentTensorPow (G.frame_isSmoothOn a) k,
    fun a b => ((Fact.out : NaturalUnderLocalIsometry).isParallel_cotangentTensorMap (G.frame_isLocalIsometry a b) (hκ.isParallel_pullback a b)).2 k⟩

theorem isSmoothSection_covariantDeriv [Fact NaturalUnderLocalIsometry] (hκ : κ.IsMetricConnection G Γ) {u : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) :
    (κ.cotangentTensor G).IsSmoothSection fun a => covariantDeriv (G.frame a) (Γ a) (u a) :=
  ⟨fun a => contDiffOn_covariantDeriv (G.frame_isSmoothOn a) (hκ.isMetricOn a).contDiffOn (hu.1 a), fun a b x hx =>
    ((Fact.out : NaturalUnderLocalIsometry).covariantDeriv_eq_of_isParallel (G.frame_isLocalIsometry a b) (hκ.isParallel_pullback a b) (hκ.isMetricOn b).contDiffOn (hu.1 b)
      (fun y hy => hu.2 a b y hy) x hx).1⟩

theorem isSmoothSection_iteratedCovariantDerivTensor [Fact NaturalUnderLocalIsometry] (hκ : κ.IsMetricConnection G Γ) {u : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) (k : ℕ) :
    (κ.cotangentTensorPow G k).IsSmoothSection fun a => iteratedCovariantDerivTensor (G.frame a) (Γ a) k (u a) :=
  ⟨fun a => contDiffOn_iteratedCovariantDeriv (G.frame_isSmoothOn a) (hκ.isMetricOn a).contDiffOn (hu.1 a) k, fun a b x hx =>
    ((Fact.out : NaturalUnderLocalIsometry).covariantDeriv_eq_of_isParallel (G.frame_isLocalIsometry a b) (hκ.isParallel_pullback a b) (hκ.isMetricOn b).contDiffOn (hu.1 b)
      (fun y hy => hu.2 a b y hy) x hx).2.1 k⟩

theorem isSmoothSection_divCovariantDeriv [Fact NaturalUnderLocalIsometry] (hκ : κ.IsMetricConnection G Γ) {u : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) :
    κ.IsSmoothSection fun a => divCovariantDeriv (G.frame a) (Γ a) (u a) :=
  ⟨fun a => contDiffOn_traceSecondCovariantDeriv (G.frame_isSmoothOn a) (hκ.isMetricOn a).contDiffOn (hu.1 a), fun a b x hx =>
    ((Fact.out : NaturalUnderLocalIsometry).covariantDeriv_eq_of_isParallel (G.frame_isLocalIsometry a b) (hκ.isParallel_pullback a b) (hκ.isMetricOn b).contDiffOn (hu.1 b)
      (fun y hy => hu.2 a b y hy) x hx).2.2⟩

theorem isSmoothSection_divergence [Fact NaturalUnderLocalIsometry] (hκ : κ.IsMetricConnection G Γ) {w : 𝒜.LocalFamily (CotangentTensor W)} (hw : (κ.cotangentTensor G).IsSmoothSection w) :
    κ.IsSmoothSection fun a => divergence (G.frame a) (Γ a) (w a) :=
  ⟨fun a => contDiffOn_divergence (G.frame_isSmoothOn a) (hκ.isMetricOn a).contDiffOn (hw.1 a), fun a b x hx =>
    (Fact.out : NaturalUnderLocalIsometry).divergence_eq_of_isParallel (G.frame_isLocalIsometry a b) (hκ.isParallel_pullback a b) (hw.1 b) (fun y hy => hw.2 a b y hy) x hx⟩

theorem isSmoothSection_secondCovariantDeriv [Fact NaturalUnderLocalIsometry] (hκ : κ.IsMetricConnection G Γ) {u : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) :
    ((κ.cotangentTensor G).cotangentTensor G).IsSmoothSection fun a => iteratedCovariantDerivTwo (G.frame a) (Γ a) (u a) :=
  isSmoothSection_covariantDeriv G (isMetricConnection_cotangentTensor G hκ) (isSmoothSection_covariantDeriv G hκ hu)

theorem isSmoothSection_firstOrderOperator [Fact NaturalUnderLocalIsometry] (hκ : κ.IsMetricConnection G Γ) {κ' : TransitionCocycle 𝒜 W'} {γ : Fin 4 → (W →L[ℝ] W')}
    (hγ : (κ.cotangentTensor G).IsConstantBundleMap κ' (principalSymbol γ)) {u : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) :
    κ'.IsSmoothSection fun a => covariantFirstOrderOperator (G.frame a) (Γ a) γ (u a) := by
  have hc := isSmoothSection_covariantDeriv G hκ hu
  refine ⟨fun a => contDiffOn_firstOrderOperator_of_frame (G.frame_isSmoothOn a) (hκ.isMetricOn a).contDiffOn (hu.1 a) γ, fun a b x hx => ?_⟩
  simp only [firstOrderOperator_eq_principalSymbol]
  have h2 := hc.2 a b x hx
  dsimp only at h2
  rw [h2, ← ContinuousLinearMap.comp_apply, ← hγ a b x hx]
  rfl

theorem isSmoothSection_curvature [Fact NaturalUnderLocalIsometry] [Fact LocalIsometryNaturality] [Fact ParallelMapProperties] (hκ : κ.IsMetricConnection G Γ)
    {u : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) : ((κ.cotangentTensor G).cotangentTensor G).IsSmoothSection fun a x =>
      WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => curvature (G.frame a) (Γ a) x i j (u a x) := by
  refine ⟨fun a => ?_, fun a b x hx => ?_⟩
  · exact contDiffOn_toLp fun i => contDiffOn_toLp fun j =>
      (contDiffOn_curvature (G.frame_isSmoothOn a) (hκ.isMetricOn a).contDiffOn i j).clm_apply (hu.1 a)
  · have hI := G.frame_isLocalIsometry a b
    have hpull := ((Fact.out : LocalIsometryNaturality).isMetricOn_pullback (Γ' := Γ b) hI).1 (hκ.isMetricOn b).contDiffOn
    have hc := (Fact.out : ParallelMapProperties).curvature_comp_eq_comp_curvature hI.source_smoothOn hpull
      ((hκ.isMetricOn a).contDiffOn.mono Set.inter_subset_left) (hκ.isParallel_pullback a b) x hx
    have hp := (Fact.out : NaturalUnderLocalIsometry).curvature_pullback hI (hκ.isMetricOn b).contDiffOn x hx
    apply WithLp.ofLp_injective
    funext i
    apply WithLp.ofLp_injective
    funext j
    have h1 := congrArg (fun L => L (u b (𝒜.transition a b x))) (hc i j)
    simp only [ContinuousLinearMap.comp_apply] at h1
    dsimp only
    rw [hu.2 a b x hx, h1, hp i j]
    simp [TransitionCocycle.cotangentTensor, cotangentTensorMap_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]

end MetricConnectionSmoothSections
open MetricConnectionSmoothSections

theorem hasMetricConnectionCalculus_of_isometry_parallel [Fact NaturalUnderLocalIsometry] [Fact LocalIsometryNaturality] [Fact ParallelMapProperties] [Fact HasSmoothSectionCalculus] : HasMetricConnectionCalculus := by
  intro X _ _ _ _ _ 𝒜 G
  refine ⟨isContinuous_and_isSmooth_scalarCurvature G, fun {W} _ _ _ => isMetricConnection_trivial_zero G, ?_⟩
  intro W _ _ _ W' _ _ _ κ Γ κ' Γ' hv hκ
  exact
    { cotangentTensor_isMetricConnection := isMetricConnection_cotangentTensor G hκ
      isMetricConnection_cotangentTensorPow := isMetricConnection_cotangentTensorPow G hκ
      orthogonalSum_isMetricConnection := fun hκ' => isMetricConnection_orthogonalSum G hκ hκ'
      isSmoothSection_covariantDeriv := fun hu => isSmoothSection_covariantDeriv G hκ hu
      isSmoothSection_secondCovariantDeriv := fun hu => isSmoothSection_secondCovariantDeriv G hκ hu
      isSmoothSection_iteratedCovariantDerivTensor := fun hu k => isSmoothSection_iteratedCovariantDerivTensor G hκ hu k
      isSmoothSection_divergence := fun hw => isSmoothSection_divergence G hκ hw
      isSmoothSection_traceSecondCovariantDeriv := fun hu => isSmoothSection_divCovariantDeriv G hκ hu
      isSmoothSection_firstOrderOperator := fun {γ} hγ {u} hu => isSmoothSection_firstOrderOperator G hκ hγ hu
      hom_principalSymbol_adjoint := fun hv' {γ γs} hadj hγ => isConstantBundleMap_principalSymbol_adjoint G hv hv' hadj hγ
      isSmoothSection_curvature := fun hu => isSmoothSection_curvature G hκ hu }

instance instFactHasMetricConnectionCalculus
    [Fact NaturalUnderLocalIsometry] [Fact LocalIsometryNaturality] [Fact ParallelMapProperties] [Fact HasSmoothSectionCalculus] : Fact HasMetricConnectionCalculus :=
  ⟨hasMetricConnectionCalculus_of_isometry_parallel⟩

end MonopoleEquations
