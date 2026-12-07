import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeLocalIsometry
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace SphereFormExactness

abbrev TrivialRepSpace : Type := EuclideanSpace ℝ (Fin 0)
theorem trivialRepSpace_eq_zero (v : TrivialRepSpace) : v = 0 := by ext i; exact i.elim0
theorem trivialRepSpace_clm_eq (A B : TrivialRepSpace →L[ℝ] TrivialRepSpace) : A = B := by
  ext v
  rw [trivialRepSpace_eq_zero v]; simp
def trivialRepresentation : QuaternionicRepresentation 0 0 TrivialRepSpace := ⟨0, 0⟩
theorem trivialRepresentation_isQuaternionicUnitary : trivialRepresentation.IsQuaternionicUnitary where
  quaternionMul_one := trivialRepSpace_clm_eq _ _
  quaternionMul_mul _ _ := trivialRepSpace_clm_eq _ _
  inner_quaternionMul_left a v w := by rw [trivialRepSpace_eq_zero v, trivialRepSpace_eq_zero w]; simp
  contDiff_groupAction := by
    show ContDiff ℝ ∞ (fun _ : GaugeAmbientAlgebra 0 0 => (0 : TrivialRepSpace →L[ℝ] TrivialRepSpace))
    exact contDiff_const
  groupAction_one := trivialRepSpace_clm_eq _ _
  groupAction_mul _ _ := trivialRepSpace_clm_eq _ _
  inner_groupAction_left g v w := by rw [trivialRepSpace_eq_zero v, trivialRepSpace_eq_zero w]; simp
  groupAction_commute_quaternionMul _ _ := trivialRepSpace_clm_eq _ _

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X]

instance instNeZeroNumChartsToFiniteAtlas (T : InversionChartPair X) : NeZero T.toFiniteAtlas.numCharts := ⟨by simp [InversionChartPair.toFiniteAtlas]⟩

theorem chartIndex_eq_zero_or_one (T : InversionChartPair X) (a : Fin T.toFiniteAtlas.numCharts) : a = 0 ∨ a = 1 := by
  have h : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  exact h a

theorem chartIndex_zero_ne_one (T : InversionChartPair X) : (0 : Fin T.toFiniteAtlas.numCharts) ≠ 1 := by
  have h : (0 : Fin 2) ≠ 1 := by decide
  exact h

theorem chartIndex_one_ne_zero (T : InversionChartPair X) : (1 : Fin T.toFiniteAtlas.numCharts) ≠ 0 := fun h => chartIndex_zero_ne_one T h.symm

theorem isSection_of_eq_on_overlap (hA : AtlasPropertiesHold) (hK : HasSmoothSectionCalculus) (T : InversionChartPair X) (G : OrthonormalFrameMetric T.toFiniteAtlas) {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle T.toFiniteAtlas W)
    (hκ : κ.IsOrthogonalCocycle) (u : T.toFiniteAtlas.LocalFamily W)
    (h01 : ∀ x ∈ T.toFiniteAtlas.overlap (0 : Fin T.toFiniteAtlas.numCharts) (1 : Fin T.toFiniteAtlas.numCharts), u (0 : Fin T.toFiniteAtlas.numCharts) x = κ (0 : Fin T.toFiniteAtlas.numCharts) (1 : Fin T.toFiniteAtlas.numCharts) x (u (1 : Fin T.toFiniteAtlas.numCharts) (T.toFiniteAtlas.transition (0 : Fin T.toFiniteAtlas.numCharts) (1 : Fin T.toFiniteAtlas.numCharts) x))) :
    κ.IsSection u := by
  have hadm := hA T.toFiniteAtlas
  intro a b x hx
  by_cases hab : a = b
  · subst hab
    have hxU : x ∈ T.toFiniteAtlas.chartTarget a := hadm.overlap_subset a a hx
    rw [hadm.transition_self a x hxU, hκ.apply_self_eq_one a x hxU]; rfl
  rcases chartIndex_eq_zero_or_one T a with rfl | rfl <;> rcases chartIndex_eq_zero_or_one T b with rfl | rfl
  · exact absurd rfl hab
  · exact h01 x hx
  · have hy := hadm.transition_mem_overlap _ _ x hx
    have h1 := h01 _ hy
    have hψ : T.toFiniteAtlas.transition (0 : Fin T.toFiniteAtlas.numCharts) (1 : Fin T.toFiniteAtlas.numCharts) (T.toFiniteAtlas.transition (1 : Fin T.toFiniteAtlas.numCharts) (0 : Fin T.toFiniteAtlas.numCharts) x) = x := by
      rw [hadm.transition_transition _ _ _ x hx, hadm.transition_self _ x (hadm.overlap_subset _ _ hx)]
    rw [hψ] at h1
    rw [h1]
    exact (congrArg (fun L : W →L[ℝ] W => L (u _ x)) ((hK G κ κ).apply_mul_apply_transition_eq_one hκ _ _ x hx).1).symm
  · exact absurd rfl hab

theorem exists_covariantDeriv_eq_of_antisymmetrize_eq_zero (hA : AtlasPropertiesHold) (hK : HasSmoothSectionCalculus) (hP : ClosedFormsExact) (hC : NaturalUnderLocalIsometry) (T : InversionChartPair X)
    (G : OrthonormalFrameMetric T.toFiniteAtlas) (hU : ∀ a, T.toFiniteAtlas.chartTarget a = Set.univ) (hov : ∀ a b, a ≠ b → T.toFiniteAtlas.overlap a b = {0}ᶜ)
    (α : T.toFiniteAtlas.LocalFamily (CotangentTensor ℝ)) (hα : ((TransitionCocycle.trivial T.toFiniteAtlas ℝ).cotangentTensor G).IsSmoothSection α)
    (hc : ∀ a, ∀ x ∈ T.toFiniteAtlas.chartTarget a, antisymmetrize ℝ (covariantDeriv (G.frame a) (Connection.cotangentTensor 0 (G.frame a)) (α a) x) = 0) :
    ∃ u : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u ∧
      ∀ a, ∀ x ∈ T.toFiniteAtlas.chartTarget a, covariantDeriv (G.frame a) 0 (T.toFiniteAtlas.localize u a) x = α a x := by
  have hadm := hA T.toFiniteAtlas
  have he : ∀ a, (G.frame a).IsSmoothOn Set.univ := fun a => hU a ▸ G.frame_isSmoothOn a
  have hF : ∀ a, ∃ f : RealFourSpace → ℝ, ContDiffOn ℝ ∞ f Set.univ ∧
      ∀ x ∈ (Set.univ : Set RealFourSpace), covariantDeriv (G.frame a) 0 f x = α a x := by
    intro a
    have hs : ContDiffOn ℝ ∞ (α a) Set.univ := hU a ▸ hα.1 a
    exact hP.exact_oneForm_of_starConvex (he a) (starConvex_univ 0) hs (fun x _ => hc a x (by rw [hU a]; trivial))
  choose f hfs hf using hF
  have h01 := chartIndex_zero_ne_one T
  have hI : (G.frame 0).IsLocalIsometry {0}ᶜ (G.frame 1) Set.univ (T.toFiniteAtlas.transition 0 1) (G.transitionRotation 0 1) := by
    have := G.frame_isLocalIsometry 0 1
    rwa [hov 0 1 h01, hU 1] at this
  have hoc : ({0}ᶜ : Set RealFourSpace) ⊆ Set.univ := Set.subset_univ _
  have he0 : (G.frame 0).IsSmoothOn {0}ᶜ := (he 0).mono isOpen_compl_singleton hoc
  have hcomp : ContDiffOn ℝ ∞ (fun y => f 1 (T.toFiniteAtlas.transition 0 1 y)) {0}ᶜ :=
    (hfs 1).comp hI.contDiffOn (Set.mapsTo_univ _ _)
  have hv : ∀ y ∈ ({0}ᶜ : Set RealFourSpace), fderiv ℝ (fun y => f 0 y - f 1 (T.toFiniteAtlas.transition 0 1 y)) y = 0 := by
    intro y hy
    apply fderiv_eq_zero_of_covariantDeriv_eq_zero he0 hy
    rw [covariantDeriv_sub ((he 0).differentiableAt (hfs 0) (Set.mem_univ y)) (he0.differentiableAt hcomp hy),
      covariantDeriv_comp_of_isLocalIsometry hC hI (hfs 1) hy, hf 0 y trivial, hf 1 _ trivial]
    have := hα.2 0 1 y (by rw [hov 0 1 h01]; exact hy)
    rw [this]; exact sub_self _
  have hdiff : DifferentiableOn ℝ (fun y => f 0 y - f 1 (T.toFiniteAtlas.transition 0 1 y)) {0}ᶜ :=
    (((hfs 0).mono hoc).sub hcomp).differentiableOn (by simp)
  have hconn : IsPreconnected ({0}ᶜ : Set RealFourSpace) :=
    (isConnected_compl_singleton_of_one_lt_rank (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0).isPreconnected
  have hy1 : (EuclideanSpace.single 0 1 : RealFourSpace) ∈ ({0}ᶜ : Set RealFourSpace) := by simp
  have hconst : ∀ y ∈ ({0}ᶜ : Set RealFourSpace), f 0 y - f 1 (T.toFiniteAtlas.transition 0 1 y) =
      f 0 (EuclideanSpace.single 0 1) - f 1 (T.toFiniteAtlas.transition 0 1 (EuclideanSpace.single 0 1)) :=
    fun y hy => isOpen_compl_singleton.is_const_of_fderiv_eq_zero hconn hdiff hv hy hy1
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = f 0 (EuclideanSpace.single 0 1) -
      f 1 (T.toFiniteAtlas.transition 0 1 (EuclideanSpace.single 0 1)) := ⟨_, rfl⟩
  obtain ⟨F, hFdef⟩ : ∃ F : T.toFiniteAtlas.LocalFamily ℝ, F = fun a => if a = 0 then f 0 else fun z => f 1 z + c :=
    ⟨_, rfl⟩
  have hF0 : F 0 = f 0 := by rw [hFdef]; simp
  have hF1 : F 1 = fun z => f 1 z + c := by rw [hFdef]; simp [chartIndex_one_ne_zero T]
  have hKt := hK G (TransitionCocycle.trivial T.toFiniteAtlas ℝ) (TransitionCocycle.trivial T.toFiniteAtlas ℝ)
  have hFsmooth : T.toFiniteAtlas.IsSmooth F := by
    intro a
    rw [hU a]
    rcases chartIndex_eq_zero_or_one T a with rfl | rfl
    · rw [hF0]; exact hfs 0
    · rw [hF1]; exact (hfs 1).add contDiffOn_const
  have hSec : (TransitionCocycle.trivial T.toFiniteAtlas ℝ).IsSection F := by
    refine isSection_of_eq_on_overlap hA hK T G _ hKt.trivial_isOrthogonalCocycle F fun x hx => ?_
    have hx' : x ∈ ({0}ᶜ : Set RealFourSpace) := by rw [← hov 0 1 h01]; exact hx
    rw [hF0, hF1]
    show f 0 x = f 1 (T.toFiniteAtlas.transition 0 1 x) + c
    have := hconst x hx'
    rw [← hcdef] at this
    linarith
  have hIsFun : T.toFiniteAtlas.IsCompatible F := (hKt.trivial_isSmoothSection_iff.1 ⟨hFsmooth, hSec⟩).2
  refine ⟨T.toFiniteAtlas.globalize F, hadm.contMDiff_globalize hIsFun hFsmooth, fun a x _ => ?_⟩
  have hloc : T.toFiniteAtlas.localize (T.toFiniteAtlas.globalize F) a = F a := by
    funext z
    exact hadm.globalize_chart_symm hIsFun a z (by rw [hU a]; trivial)
  rw [hloc]
  rcases chartIndex_eq_zero_or_one T a with rfl | rfl
  · rw [hF0]; exact hf 0 x trivial
  · rw [hF1, ← hf 1 x trivial]
    ext i
    simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv]

theorem exists_antisymmetrize_covariantDeriv_eq_of_isClosedTwoForm (hA : AtlasPropertiesHold) (hK : HasSmoothSectionCalculus) (hP : ClosedFormsExact) (hC : NaturalUnderLocalIsometry) (hIA : LocalIsometryNaturality)
    (hR : CurvatureIdentities) (T : InversionChartPair X) (G : OrthonormalFrameMetric T.toFiniteAtlas) (hU : ∀ a, T.toFiniteAtlas.chartTarget a = Set.univ)
    (hov : ∀ a b, a ≠ b → T.toFiniteAtlas.overlap a b = {0}ᶜ) (f : T.toFiniteAtlas.LocalFamily (CotangentTensor (CotangentTensor ℝ))) (hf : G.IsClosedTwoForm f) :
    ∃ α, ((TransitionCocycle.trivial T.toFiniteAtlas ℝ).cotangentTensor G).IsSmoothSection α ∧
      ∀ a, ∀ x ∈ T.toFiniteAtlas.chartTarget a, antisymmetrize ℝ (covariantDeriv (G.frame a) (Connection.cotangentTensor 0 (G.frame a)) (α a) x) = f a x := by
  have hadm := hA T.toFiniteAtlas
  have he : ∀ a, (G.frame a).IsSmoothOn Set.univ := fun a => hU a ▸ G.frame_isSmoothOn a
  have hB : ∀ a, ∃ β : RealFourSpace → CotangentTensor ℝ, ContDiffOn ℝ ∞ β Set.univ ∧
      ∀ x ∈ (Set.univ : Set RealFourSpace), antisymmetrize ℝ (covariantDeriv (G.frame a) (Connection.cotangentTensor 0 (G.frame a)) β x) = f a x := by
    intro a
    have hs : ContDiffOn ℝ ∞ (f a) Set.univ := hU a ▸ hf.isSmoothSection.1 a
    exact hP.exact_twoForm_of_starConvex (he a) (starConvex_univ 0) hs (fun x _ => hf.antisymm a x (by rw [hU a]; trivial))
      (fun x _ => hf.cyclic_sum_covariantDeriv_eq_zero a x (by rw [hU a]; trivial))
  choose β hβs hβ using hB
  have h01 := chartIndex_zero_ne_one T
  have h10 := chartIndex_one_ne_zero T
  have hI : (G.frame 0).IsLocalIsometry {0}ᶜ (G.frame 1) Set.univ (T.toFiniteAtlas.transition 0 1) (G.transitionRotation 0 1) := by
    have := G.frame_isLocalIsometry 0 1
    rwa [hov 0 1 h01, hU 1] at this
  have hI' : (G.frame 1).IsLocalIsometry {0}ᶜ (G.frame 0) Set.univ (T.toFiniteAtlas.transition 1 0) (G.transitionRotation 1 0) := by
    have := G.frame_isLocalIsometry 1 0
    rwa [hov 1 0 h10, hU 0] at this
  have hoc : ({0}ᶜ : Set RealFourSpace) ⊆ Set.univ := Set.subset_univ _
  have he0 : (G.frame 0).IsSmoothOn {0}ᶜ := (he 0).mono isOpen_compl_singleton hoc
  have hT1 : ContDiffOn ℝ ∞ (fun y => pullbackTensorMap (G.transitionRotation 0 1 y) (1 : ℝ →L[ℝ] ℝ) (β 1 (T.toFiniteAtlas.transition 0 1 y)))
      {0}ᶜ := contDiffOn_cotangentTensorMap (hIA.contDiffOn_frameChange hI) ((hβs 1).comp hI.contDiffOn (Set.mapsTo_univ _ _))
  have hγs : ContDiffOn ℝ ∞
      (fun y => β 0 y - pullbackTensorMap (G.transitionRotation 0 1 y) (1 : ℝ →L[ℝ] ℝ) (β 1 (T.toFiniteAtlas.transition 0 1 y))) {0}ᶜ :=
    ((hβs 0).mono hoc).sub hT1
  have hγ : ∀ x, x ≠ 0 → antisymmetrize ℝ (covariantDeriv (G.frame 0) (Connection.cotangentTensor 0 (G.frame 0))
      (fun y => β 0 y - pullbackTensorMap (G.transitionRotation 0 1 y) (1 : ℝ →L[ℝ] ℝ) (β 1 (T.toFiniteAtlas.transition 0 1 y))) x) = 0 := by
    intro x hx
    have hxo : x ∈ ({0}ᶜ : Set RealFourSpace) := hx
    rw [covariantDeriv_sub (he0.differentiableAt ((hβs 0).mono hoc) hxo) (he0.differentiableAt hT1 hxo), map_sub,
      covariantDeriv_cotangentTensorMap_comp_of_isLocalIsometry hC hI (hβs 1) hxo, antisymmetrize_cotangentTensorMap, hβ 0 x trivial, hβ 1 _ trivial]
    have hsec := hf.isSmoothSection.2 0 1 x (by rw [hov 0 1 h01]; exact hx)
    rw [hsec]; exact sub_self _
  obtain ⟨h, hhs, hh⟩ := hP.exact_oneForm_of_punctured he0 hγs hγ
  obtain ⟨χ, hχ⟩ := hadm.exists_isPartitionOfUnity
  have hsum : ∀ p, χ 0 p + χ 1 p = 1 := fun p => by
    have := hχ.sum_eq_one p
    exact (Fin.sum_univ_two (fun a : Fin 2 => χ a p)).symm.trans this
  have hvan : ∀ a b : Fin T.toFiniteAtlas.numCharts, a ≠ b →
      (fun y => χ b ((T.toFiniteAtlas.chart a).symm y)) =ᶠ[𝓝 0] (0 : RealFourSpace → ℝ) := by
    intro a b hab
    have hp : (T.toFiniteAtlas.chart a).symm 0 ∉ tsupport (χ b) := fun hm =>
      absurd ((T.symm_mem_source_iff_ne_zero a b hab 0).1 (hχ.tsupport_subset b hm)) (by simp)
    have hcont : ContinuousAt (T.toFiniteAtlas.chart a).symm 0 := (T.toFiniteAtlas.chart a).continuousAt_symm (by
      show (0 : RealFourSpace) ∈ (T.chart a).target
      rw [T.chart_target_eq_univ a]; trivial)
    exact Filter.Tendsto.eventually hcont (notMem_tsupport_iff_eventuallyEq.1 hp)
  have hcs : ∀ a b, ContDiff ℝ ∞ (fun y => χ b ((T.toFiniteAtlas.chart a).symm y)) := fun a b => by
    have := hadm.isSmooth_localize (hχ.contMDiff b) a
    rw [hU a] at this
    exact contDiffOn_univ.1 this
  obtain ⟨k0, hk0def⟩ : ∃ k : RealFourSpace → ℝ, k = fun y => χ 1 ((T.toFiniteAtlas.chart 0).symm y) * h y := ⟨_, rfl⟩
  obtain ⟨k1, hk1def⟩ : ∃ k : RealFourSpace → ℝ,
      k = fun z => χ 0 ((T.toFiniteAtlas.chart 1).symm z) * h (T.toFiniteAtlas.transition 1 0 z) := ⟨_, rfl⟩
  have hk0 : ContDiff ℝ ∞ k0 := hk0def ▸ contDiff_mul_of_eventuallyEq_zero (hcs 0 1) hhs (hvan 0 1 h01)
  have hmaps : Set.MapsTo (T.toFiniteAtlas.transition 1 0) {0}ᶜ {0}ᶜ := fun z hz => by
    have := hadm.transition_mem_overlap 1 0 z (by rw [hov 1 0 h10]; exact hz)
    rwa [hov 0 1 h01] at this
  have hk1 : ContDiff ℝ ∞ k1 := hk1def ▸ contDiff_mul_of_eventuallyEq_zero (hcs 1 0) (hhs.comp hI'.contDiffOn hmaps) (hvan 1 0 h10)
  obtain ⟨α, hαdef⟩ : ∃ α : T.toFiniteAtlas.LocalFamily (CotangentTensor ℝ), α = fun a => if a = 0 then
      (fun y => β 0 y - covariantDeriv (G.frame 0) 0 k0 y) else fun z => β 1 z + covariantDeriv (G.frame 1) 0 k1 z := ⟨_, rfl⟩
  have hα0 : α 0 = fun y => β 0 y - covariantDeriv (G.frame 0) 0 k0 y := by rw [hαdef]; simp
  have hα1 : α 1 = fun z => β 1 z + covariantDeriv (G.frame 1) 0 k1 z := by rw [hαdef]; simp [h10]
  have hck : ∀ a {k : RealFourSpace → ℝ}, ContDiff ℝ ∞ k → ContDiffOn ℝ ∞ (covariantDeriv (G.frame a) 0 k) Set.univ :=
    fun a k hk => contDiffOn_covariantDeriv (he a) contDiffOn_const hk.contDiffOn
  have hKt := hK G (TransitionCocycle.trivial T.toFiniteAtlas ℝ) (TransitionCocycle.trivial T.toFiniteAtlas ℝ)
  refine ⟨α, ⟨fun a => ?_, ?_⟩, fun a x _ => ?_⟩
  · rw [hU a]
    rcases chartIndex_eq_zero_or_one T a with rfl | rfl
    · rw [hα0]; exact (hβs 0).sub (hck 0 hk0)
    · rw [hα1]; exact (hβs 1).add (hck 1 hk1)
  · refine isSection_of_eq_on_overlap hA hK T G _ (hKt.cotangentTensor_isOrthogonalCocycle hKt.trivial_isOrthogonalCocycle) α fun x hx => ?_
    have hx' : x ≠ 0 := by rw [hov 0 1 h01] at hx; exact hx
    have hxo : x ∈ ({0}ᶜ : Set RealFourSpace) := hx'
    rw [hα0, hα1]
    show β 0 x - covariantDeriv (G.frame 0) 0 k0 x = pullbackTensorMap (G.transitionRotation 0 1 x) (1 : ℝ →L[ℝ] ℝ)
      (β 1 (T.toFiniteAtlas.transition 0 1 x) + covariantDeriv (G.frame 1) 0 k1 (T.toFiniteAtlas.transition 0 1 x))
    rw [map_add, ← covariantDeriv_comp_of_isLocalIsometry hC hI hk1.contDiffOn hxo]
    have hk1ψ : (fun y => k1 (T.toFiniteAtlas.transition 0 1 y)) =ᶠ[𝓝 x]
        fun y => χ 0 ((T.toFiniteAtlas.chart 0).symm y) * h y := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx'] with y hy
      have hyov : y ∈ T.toFiniteAtlas.overlap 0 1 := by rw [hov 0 1 h01]; exact hy
      have e1 : T.toFiniteAtlas.transition 1 0 (T.toFiniteAtlas.transition 0 1 y) = y := by
        rw [hadm.transition_transition _ _ _ y hyov, hadm.transition_self _ y (hadm.overlap_subset _ _ hyov)]
      have e2 : (T.toFiniteAtlas.chart 1).symm (T.toFiniteAtlas.transition 0 1 y) = (T.toFiniteAtlas.chart 0).symm y :=
        (T.toFiniteAtlas.chart 1).left_inv ((T.symm_mem_source_iff_ne_zero 0 1 h01 y).2 hy)
      rw [hk1def]
      show χ 0 ((T.toFiniteAtlas.chart 1).symm (T.toFiniteAtlas.transition 0 1 y)) * h (T.toFiniteAtlas.transition 1 0 (T.toFiniteAtlas.transition 0 1 y)) = _
      rw [e1, e2]
    rw [(covariantDeriv_congr hk1ψ).eq_of_nhds]
    have hk0' : k0 = fun y => h y - χ 0 ((T.toFiniteAtlas.chart 0).symm y) * h y := by
      rw [hk0def]; funext y
      have := hsum ((T.toFiniteAtlas.chart 0).symm y)
      have h1 : χ 1 ((T.toFiniteAtlas.chart 0).symm y) = 1 - χ 0 ((T.toFiniteAtlas.chart 0).symm y) := by linarith
      rw [h1]; ring
    have hdh : DifferentiableAt ℝ h x := he0.differentiableAt hhs hxo
    have hdc : DifferentiableAt ℝ (fun y => χ 0 ((T.toFiniteAtlas.chart 0).symm y) * h y) x :=
      ((hcs 0 0).differentiable (by simp) x).mul hdh
    rw [hk0', covariantDeriv_sub hdh hdc, hh x hx']
    abel
  · rcases chartIndex_eq_zero_or_one T a with rfl | rfl
    · rw [hα0, covariantDeriv_sub ((he 0).differentiableAt (hβs 0) (Set.mem_univ x))
        ((he 0).differentiableAt (hck 0 hk0) (Set.mem_univ x)), map_sub, hβ 0 x trivial,
        antisymmetrize_covariantDeriv_covariantDeriv_eq_zero hR (he 0) hk0.contDiffOn (Set.mem_univ x), sub_zero]
    · rw [hα1, covariantDeriv_add ((he 1).differentiableAt (hβs 1) (Set.mem_univ x))
        ((he 1).differentiableAt (hck 1 hk1) (Set.mem_univ x)), map_add, hβ 1 x trivial,
        antisymmetrize_covariantDeriv_covariantDeriv_eq_zero hR (he 1) hk1.contDiffOn (Set.mem_univ x), add_zero]

end SphereFormExactness
end MonopoleEquations
