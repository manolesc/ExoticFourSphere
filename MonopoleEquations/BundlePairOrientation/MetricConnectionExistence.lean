import MonopoleEquations.BundlePairOrientation.BundlePairWithSymbol
import MonopoleEquations.ConnectionsAndCurvature.CurvatureIdentities
import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
open scoped RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace MetricConnectionExistence

theorem contDiffOn_directionalDeriv {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {e : Frame} {U : Set RealFourSpace}
    (he : e.IsSmoothOn U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (e.directionalDeriv i f) U := by
  have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y) U := hf.fderiv_of_isOpen he.isOpen (by simp)
  exact h1.clm_apply (he.contDiffOn.clm_apply contDiffOn_const)

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem inner_map_map_of_norm_map_eq {K : W →L[ℝ] W} (hK : ∀ v, ‖K v‖ = ‖v‖) (v w : W) : ⟪K v, K w⟫ = ⟪v, w⟫ := by
  let f : W →ₗᵢ[ℝ] W := ⟨K.toLinearMap, hK⟩
  exact f.inner_map_map v w

theorem inner_fderiv_add_inner_fderiv_eq_zero_of_norm_map {K : RealFourSpace → (W →L[ℝ] W)} {x : RealFourSpace} (hK : DifferentiableAt ℝ K x)
    (hiso : ∀ᶠ y in 𝓝 x, ∀ v, ‖K y v‖ = ‖v‖) (h : RealFourSpace) (v w : W) :
    ⟪fderiv ℝ K x h v, K x w⟫ + ⟪K x v, fderiv ℝ K x h w⟫ = 0 := by
  have hd : ∀ u : W, HasFDerivAt (fun y => K y u) ((fderiv ℝ K x).flip u) x := by
    intro u
    have := hK.hasFDerivAt.clm_apply (hasFDerivAt_const u x)
    simpa using this
  have hf := (hd v).inner ℝ (hd w)
  have hc : HasFDerivAt (fun y => ⟪K y v, K y w⟫) (0 : RealFourSpace →L[ℝ] ℝ) x :=
    (hasFDerivAt_const ⟪v, w⟫ x).congr_of_eventuallyEq (hiso.mono fun y hy => inner_map_map_of_norm_map_eq hy v w)
  have := congrArg (fun L : RealFourSpace →L[ℝ] ℝ => L h) (hf.unique hc)
  simp [fderivInnerCLM_apply] at this
  linarith

end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem mem_overlap_iff {a b : Fin 𝒜.numCharts} {x : RealFourSpace} :
    x ∈ 𝒜.overlap a b ↔ x ∈ (𝒜.chart a).target ∧ (𝒜.chart a).symm x ∈ (𝒜.chart b).source := Iff.rfl

def trivializationFlatConnection (G : OrthonormalFrameMetric 𝒜) (κ : TransitionCocycle 𝒜 W) (a c : Fin 𝒜.numCharts) : Connection W := fun x i =>
  -((G.frame a).directionalDeriv i (κ a c) x * κ c a (𝒜.transition a c x))

def weightedFlatConnection (G : OrthonormalFrameMetric 𝒜) (κ : TransitionCocycle 𝒜 W) (χ : Fin 𝒜.numCharts → X → ℝ) (a c : Fin 𝒜.numCharts) : Connection W :=
  (𝒜.overlap a c).indicator fun x => χ c ((𝒜.chart a).symm x) • trivializationFlatConnection G κ a c x

def gluedConnection (G : OrthonormalFrameMetric 𝒜) (κ : TransitionCocycle 𝒜 W) (χ : Fin 𝒜.numCharts → X → ℝ) : Fin 𝒜.numCharts → Connection W :=
  fun a x => ∑ c, weightedFlatConnection G κ χ a c x

theorem partitionOfUnity_eq_zero_of_notMem_overlap {χ : Fin 𝒜.numCharts → X → ℝ} (hχ : 𝒜.IsPartitionOfUnity χ) {a c : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.chartTarget a) (hc : x ∉ 𝒜.overlap a c) : χ c ((𝒜.chart a).symm x) = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hc (mem_overlap_iff.2 ⟨hx, hχ.tsupport_subset c h⟩)

theorem weightedFlatConnection_eq_smul {G : OrthonormalFrameMetric 𝒜} {κ : TransitionCocycle 𝒜 W} {χ : Fin 𝒜.numCharts → X → ℝ} (hχ : 𝒜.IsPartitionOfUnity χ)
    {a c : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    weightedFlatConnection G κ χ a c x = χ c ((𝒜.chart a).symm x) • trivializationFlatConnection G κ a c x := by
  by_cases h : x ∈ 𝒜.overlap a c
  · simp [weightedFlatConnection, Set.indicator_of_mem h]
  · simp [weightedFlatConnection, Set.indicator_of_notMem h, partitionOfUnity_eq_zero_of_notMem_overlap hχ hx h]

theorem gluedConnection_apply_eq_sum_smul {G : OrthonormalFrameMetric 𝒜} {κ : TransitionCocycle 𝒜 W} {χ : Fin 𝒜.numCharts → X → ℝ} (hχ : 𝒜.IsPartitionOfUnity χ)
    {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) (i : Fin 4) :
    gluedConnection G κ χ a x i = ∑ c, χ c ((𝒜.chart a).symm x) • trivializationFlatConnection G κ a c x i := by
  simp only [gluedConnection, Finset.sum_apply, weightedFlatConnection_eq_smul hχ hx, Pi.smul_apply]

theorem contDiffOn_trivializationFlatConnection (hA : 𝒜.IsAdmissible) (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (hv : κ.IsOrthogonalCocycle) (a c : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (trivializationFlatConnection G κ a c) (𝒜.overlap a c) := by
  have he : (G.frame a).IsSmoothOn (𝒜.overlap a c) := (G.frame_isLocalIsometry a c).source_smoothOn
  have hinv : ContDiffOn ℝ ∞ (fun x => κ c a (𝒜.transition a c x)) (𝒜.overlap a c) :=
    (hv.contDiffOn c a).comp (hA.contDiffOn_transition a c) fun x hx => hA.transition_mem_overlap a c x hx
  exact contDiffOn_pi.2 fun i => ((contDiffOn_directionalDeriv he (hv.contDiffOn a c) i).mul hinv).neg

theorem contDiffOn_weightedFlatConnection (hA : 𝒜.IsAdmissible) (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (hv : κ.IsOrthogonalCocycle)
    {χ : Fin 𝒜.numCharts → X → ℝ} (hχ : 𝒜.IsPartitionOfUnity χ) (a c : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (weightedFlatConnection G κ χ a c) (𝒜.chartTarget a) := by
  have hχs : ContDiffOn ℝ ∞ (fun x => χ c ((𝒜.chart a).symm x)) (𝒜.chartTarget a) := hA.isSmooth_localize (hχ.contMDiff c) a
  apply contDiffOn_of_locally_contDiffOn
  intro x hx
  by_cases hxb : x ∈ 𝒜.overlap a c
  · refine ⟨𝒜.overlap a c, hA.isOpen_overlap a c, hxb, ?_⟩
    have h1 : ContDiffOn ℝ ∞ (fun x => χ c ((𝒜.chart a).symm x) • trivializationFlatConnection G κ a c x) (𝒜.overlap a c) :=
      (hχs.mono (hA.overlap_subset a c)).smul (contDiffOn_trivializationFlatConnection hA G hv a c)
    refine (h1.mono Set.inter_subset_right).congr fun y hy => ?_
    simp [weightedFlatConnection, Set.indicator_of_mem hy.2]
  · have hN : IsOpen ((𝒜.chart a).target ∩ (𝒜.chart a).symm ⁻¹' (tsupport (χ c))ᶜ) :=
      (𝒜.chart a).continuousOn_symm.isOpen_inter_preimage (𝒜.chart a).open_target
        (isClosed_tsupport _).isOpen_compl
    have hxt : x ∈ (𝒜.chart a).target := hx
    refine ⟨_, hN, ⟨hxt, fun h => hxb (mem_overlap_iff.2 ⟨hxt, hχ.tsupport_subset c h⟩)⟩,
      (contDiffOn_const (c := (0 : Fin 4 → (W →L[ℝ] W)))).congr fun y hy => ?_⟩
    have h0 : χ c ((𝒜.chart a).symm y) = 0 := image_eq_zero_of_notMem_tsupport hy.2.2
    by_cases hyb : y ∈ 𝒜.overlap a c
    · simp [weightedFlatConnection, Set.indicator_of_mem hyb, h0]
    · simp [weightedFlatConnection, Set.indicator_of_notMem hyb]

theorem cocycle_mul_cocycle_swap_transition_eq_one (hA : 𝒜.IsAdmissible) {κ : TransitionCocycle 𝒜 W} (hv : κ.IsOrthogonalCocycle) {a b : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.overlap a b) : κ a b x * κ b a (𝒜.transition a b x) = 1 := by
  have hxU : x ∈ 𝒜.chartTarget a := hA.overlap_subset a b hx
  have h := hv.mul_comp_eq a b a x ⟨hx, by rw [hA.overlap_self]; exact hxU⟩
  rw [h, hv.apply_self_eq_one a x hxU]

theorem cocycle_swap_transition_mul_cocycle_eq_one (hA : 𝒜.IsAdmissible) {κ : TransitionCocycle 𝒜 W} (hv : κ.IsOrthogonalCocycle) {a b : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.overlap a b) : κ b a (𝒜.transition a b x) * κ a b x = 1 := by
  have hy := hA.transition_mem_overlap a b x hx
  have h := cocycle_mul_cocycle_swap_transition_eq_one hA hv hy
  rwa [hA.transition_transition a b a x hx, hA.transition_self a x (hA.overlap_subset a b hx)] at h

theorem differentiableAt_of_contDiffOn_overlap (hA : 𝒜.IsAdmissible) {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : RealFourSpace → A}
    {a b : Fin 𝒜.numCharts} (hf : ContDiffOn ℝ ∞ f (𝒜.overlap a b)) {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    DifferentiableAt ℝ f x :=
  (hf.differentiableOn (by simp) x hx).differentiableAt ((hA.isOpen_overlap a b).mem_nhds hx)

theorem inner_trivializationFlatConnection_apply_eq_neg (hA : 𝒜.IsAdmissible) (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (hv : κ.IsOrthogonalCocycle) {a c : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.overlap a c) (i : Fin 4) (v w : W) :
    ⟪trivializationFlatConnection G κ a c x i v, w⟫ = -⟪v, trivializationFlatConnection G κ a c x i w⟫ := by
  have hKK := cocycle_mul_cocycle_swap_transition_eq_one hA hv hx
  have hiso : ∀ᶠ y in 𝓝 x, ∀ u, ‖κ a c y u‖ = ‖u‖ :=
    Filter.mem_of_superset ((hA.isOpen_overlap a c).mem_nhds hx) fun y hy => hv.norm_apply_eq a c y hy
  have hs := inner_fderiv_add_inner_fderiv_eq_zero_of_norm_map (differentiableAt_of_contDiffOn_overlap hA (hv.contDiffOn a c) hx) hiso ((G.frame a).basisVector i x)
    (κ c a (𝒜.transition a c x) v) (κ c a (𝒜.transition a c x) w)
  have hw : ∀ u, κ a c x (κ c a (𝒜.transition a c x) u) = u := fun u => by
    rw [← ContinuousLinearMap.mul_apply, hKK]; rfl
  rw [hw, hw] at hs
  simp only [trivializationFlatConnection, Frame.directionalDeriv, ContinuousLinearMap.neg_apply, ContinuousLinearMap.mul_apply,
    inner_neg_left, inner_neg_right, neg_neg]
  linarith

theorem inner_gluedConnection_apply_eq_neg {G : OrthonormalFrameMetric 𝒜} (hA : 𝒜.IsAdmissible) {κ : TransitionCocycle 𝒜 W} (hv : κ.IsOrthogonalCocycle)
    {χ : Fin 𝒜.numCharts → X → ℝ} (hχ : 𝒜.IsPartitionOfUnity χ) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) (i : Fin 4)
    (v w : W) : ⟪gluedConnection G κ χ a x i v, w⟫ = -⟪v, gluedConnection G κ χ a x i w⟫ := by
  rw [gluedConnection_apply_eq_sum_smul hχ hx]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : x ∈ 𝒜.overlap a c
  · rw [inner_trivializationFlatConnection_apply_eq_neg hA G hv hc]; ring
  · simp [partitionOfUnity_eq_zero_of_notMem_overlap hχ hx hc]

theorem trivializationFlatConnection_mul_cocycle_eq (hA : 𝒜.IsAdmissible) (hI : LocalIsometryNaturality) (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (hv : κ.IsOrthogonalCocycle)
    {a b c : Fin 𝒜.numCharts} {x : RealFourSpace} (hab : x ∈ 𝒜.overlap a b) (hac : x ∈ 𝒜.overlap a c) (i : Fin 4) :
    trivializationFlatConnection G κ a c x i * κ a b x = -(G.frame a).directionalDeriv i (κ a b) x +
      κ a b x * ∑ j, G.transitionRotation a b x (EuclideanSpace.single i 1) j • trivializationFlatConnection G κ b c (𝒜.transition a b x) j := by
  have hy0 : 𝒜.transition a b x ∈ 𝒜.overlap b c := hA.transition_mem_overlap_of_mem_inter a b c x ⟨hab, hac⟩
  have hMinv := cocycle_mul_cocycle_swap_transition_eq_one hA hv hy0
  have hKinv := cocycle_swap_transition_mul_cocycle_eq_one hA hv hac
  have hcoc := hv.mul_comp_eq a b c x ⟨hab, hac⟩
  have hev : κ a c =ᶠ[𝓝 x] fun y => κ a b y * κ b c (𝒜.transition a b y) :=
    Filter.mem_of_superset (((hA.isOpen_overlap a b).inter (hA.isOpen_overlap a c)).mem_nhds ⟨hab, hac⟩)
      fun y hy => (hv.mul_comp_eq a b c y hy).symm
  have hL := differentiableAt_of_contDiffOn_overlap hA (hv.contDiffOn a b) hab
  have hM := differentiableAt_of_contDiffOn_overlap hA (hv.contDiffOn b c) hy0
  have hψ := differentiableAt_of_contDiffOn_overlap hA (hA.contDiffOn_transition a b) hab
  have hMψ : DifferentiableAt ℝ (fun y => κ b c (𝒜.transition a b y)) x := hM.comp x hψ
  have h1 : (G.frame a).directionalDeriv i (κ a c) x = (G.frame a).directionalDeriv i (κ a b) x * κ b c (𝒜.transition a b x) +
      κ a b x * (G.frame a).directionalDeriv i (fun y => κ b c (𝒜.transition a b y)) x := by
    unfold Frame.directionalDeriv
    have hh : HasFDerivAt (fun y => κ a b y * κ b c (𝒜.transition a b y)) _ x :=
      hL.hasFDerivAt.mul' hMψ.hasFDerivAt
    rw [hev.fderiv_eq, hh.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    abel
  have h2 := hI.directionalDeriv_comp (G.frame_isLocalIsometry a b) x hab hM i
  rw [h2] at h1
  have hKL : κ c a (𝒜.transition a c x) * κ a b x = κ c b (𝒜.transition b c (𝒜.transition a b x)) := by
    calc κ c a (𝒜.transition a c x) * κ a b x
        = κ c a (𝒜.transition a c x) * κ a b x * (κ b c (𝒜.transition a b x) * κ c b (𝒜.transition b c (𝒜.transition a b x))) := by
          rw [hMinv, mul_one]
      _ = κ c a (𝒜.transition a c x) * (κ a b x * κ b c (𝒜.transition a b x)) * κ c b (𝒜.transition b c (𝒜.transition a b x)) := by
          simp only [mul_assoc]
      _ = _ := by rw [hcoc, hKinv, one_mul]
  have hS : ∑ j, G.transitionRotation a b x (EuclideanSpace.single i 1) j • trivializationFlatConnection G κ b c (𝒜.transition a b x) j =
      -((∑ j, G.transitionRotation a b x (EuclideanSpace.single i 1) j • (G.frame b).directionalDeriv j (κ b c) (𝒜.transition a b x)) *
        κ c b (𝒜.transition b c (𝒜.transition a b x))) := by
    simp only [trivializationFlatConnection, smul_neg, Finset.sum_neg_distrib, Finset.sum_mul, smul_mul_assoc]
  rw [hS]
  simp only [trivializationFlatConnection]
  rw [neg_mul, mul_assoc, hKL, h1, add_mul, mul_assoc ((G.frame a).directionalDeriv i (κ a b) x), hMinv, mul_one]
  noncomm_ring

theorem directionalDeriv_cocycle_add_gluedConnection_comp_eq (hA : 𝒜.IsAdmissible) (hI : LocalIsometryNaturality) (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (hv : κ.IsOrthogonalCocycle)
    {χ : Fin 𝒜.numCharts → X → ℝ} (hχ : 𝒜.IsPartitionOfUnity χ) {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hab : x ∈ 𝒜.overlap a b)
    (i : Fin 4) : (G.frame a).directionalDeriv i (κ a b) x + gluedConnection G κ χ a x i ∘L κ a b x =
      κ a b x ∘L Connection.pullback (gluedConnection G κ χ b) (𝒜.transition a b) (G.transitionRotation a b) x i := by
  have hxU : x ∈ 𝒜.chartTarget a := hA.overlap_subset a b hab
  have hyU : 𝒜.transition a b x ∈ 𝒜.chartTarget b := hA.overlap_subset b a (hA.transition_mem_overlap a b x hab)
  have hp : (𝒜.chart b).symm (𝒜.transition a b x) = (𝒜.chart a).symm x := (𝒜.chart b).left_inv (mem_overlap_iff.1 hab).2
  show _ + gluedConnection G κ χ a x i * κ a b x =
    κ a b x * ∑ j, G.transitionRotation a b x (EuclideanSpace.single i 1) j • gluedConnection G κ χ b (𝒜.transition a b x) j
  simp only [gluedConnection_apply_eq_sum_smul hχ hxU, gluedConnection_apply_eq_sum_smul hχ hyU, hp, Finset.sum_mul]
  have hterm : ∀ c, χ c ((𝒜.chart a).symm x) • trivializationFlatConnection G κ a c x i * κ a b x =
      χ c ((𝒜.chart a).symm x) • (-(G.frame a).directionalDeriv i (κ a b) x +
        κ a b x * ∑ j, G.transitionRotation a b x (EuclideanSpace.single i 1) j • trivializationFlatConnection G κ b c (𝒜.transition a b x) j) := by
    intro c
    by_cases hc : x ∈ 𝒜.overlap a c
    · rw [smul_mul_assoc, trivializationFlatConnection_mul_cocycle_eq hA hI G hv hab hc]
    · simp [partitionOfUnity_eq_zero_of_notMem_overlap hχ hxU hc]
  rw [Finset.sum_congr rfl fun c _ => hterm c]
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hχ.sum_eq_one, one_smul,
    add_neg_cancel_left, Finset.mul_sum, Finset.smul_sum, mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
  rw [smul_comm]

theorem exists_isMetricConnection (hA : 𝒜.IsAdmissible) (hI : LocalIsometryNaturality) (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (hv : κ.IsOrthogonalCocycle) :
    ∃ Γ, κ.IsMetricConnection G Γ := by
  obtain ⟨χ, hχ⟩ := hA.exists_isPartitionOfUnity
  exact ⟨gluedConnection G κ χ, ⟨fun a => ⟨ContDiffOn.sum fun c _ => contDiffOn_weightedFlatConnection hA G hv hχ a c,
    fun x hx i v w => inner_gluedConnection_apply_eq_neg hA hv hχ hx i v w⟩,
    fun a b => ⟨hv.contDiffOn a b, fun x hx i => directionalDeriv_cocycle_add_gluedConnection_comp_eq hA hI G hv hχ hx i⟩⟩⟩

end
end MetricConnectionExistence

theorem metricConnectionsExist [Fact AtlasPropertiesHold] [Fact LocalIsometryNaturality] : MetricConnectionsExist := by
  intro X _ _ _ _ _ _ _ 𝒜 G W _ _ _ κ hv
  exact MetricConnectionExistence.exists_isMetricConnection ((@Fact.out AtlasPropertiesHold _) 𝒜) (@Fact.out LocalIsometryNaturality _) G hv

instance instFactMetricConnectionsExist [Fact AtlasPropertiesHold] [Fact LocalIsometryNaturality] : Fact MetricConnectionsExist :=
  ⟨metricConnectionsExist⟩
end MonopoleEquations
