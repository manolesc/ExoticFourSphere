import MonopoleEquations.LinearizationLimits.WordSpanProjectorThickening
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ExtendedLinearizationAssembly

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem orthogonalSumMk_fst (u : W) (v : W') : (orthogonalSumMk u v).fst = u := rfl
theorem orthogonalSumMk_snd (u : W) (v : W') : (orthogonalSumMk u v).snd = v := rfl
theorem orthogonalSumMk_add (u u' : W) (v v' : W') : orthogonalSumMk u v + orthogonalSumMk u' v' = orthogonalSumMk (u + u') (v + v') := rfl
theorem orthogonalSumMk_zero : orthogonalSumMk (0 : W) (0 : W') = 0 := rfl
theorem smul_orthogonalSumMk (c : ℝ) (u : W) (v : W') : c • orthogonalSumMk u v = orthogonalSumMk (c • u) (c • v) := rfl
theorem neg_orthogonalSumMk (u : W) (v : W') : -orthogonalSumMk u v = orthogonalSumMk (-u) (-v) := rfl
theorem orthogonalSumMk_sub_orthogonalSumMk (u u' : W) (v v' : W') : orthogonalSumMk u v - orthogonalSumMk u' v' = orthogonalSumMk (u - u') (v - v') := rfl
theorem orthogonalSumMk_fst_snd (z : OrthogonalSum W W') : orthogonalSumMk z.fst z.snd = z := rfl
theorem fst_add (z z' : OrthogonalSum W W') : (z + z').fst = z.fst + z'.fst := rfl
theorem snd_add (z z' : OrthogonalSum W W') : (z + z').snd = z.snd + z'.snd := rfl
theorem fst_zero : (0 : OrthogonalSum W W').fst = 0 := rfl
theorem snd_zero : (0 : OrthogonalSum W W').snd = 0 := rfl
theorem fst_smul (c : ℝ) (z : OrthogonalSum W W') : (c • z).fst = c • z.fst := rfl
theorem snd_smul (c : ℝ) (z : OrthogonalSum W W') : (c • z).snd = c • z.snd := rfl
theorem fst_neg (z : OrthogonalSum W W') : (-z).fst = -z.fst := rfl
theorem snd_neg (z : OrthogonalSum W W') : (-z).snd = -z.snd := rfl
theorem fst_sub (z z' : OrthogonalSum W W') : (z - z').fst = z.fst - z'.fst := rfl
theorem snd_sub (z z' : OrthogonalSum W W') : (z - z').snd = z.snd - z'.snd := rfl
theorem inner_orthogonalSum_eq (z z' : OrthogonalSum W W') : ⟪z, z'⟫ = ⟪z.fst, z'.fst⟫ + ⟪z.snd, z'.snd⟫ :=
  WithLp.prod_inner_apply z z'
theorem inner_orthogonalSumMk (u u' : W) (v v' : W') : ⟪orthogonalSumMk u v, orthogonalSumMk u' v'⟫ = ⟪u, u'⟫ + ⟪v, v'⟫ :=
  inner_orthogonalSum_eq _ _
theorem fst_sum {ι : Type} (s : Finset ι) (z : ι → OrthogonalSum W W') : (∑ i ∈ s, z i).fst = ∑ i ∈ s, (z i).fst :=
  map_sum (orthogonalSumFst W W') z s
theorem snd_sum {ι : Type} (s : Finset ι) (z : ι → OrthogonalSum W W') : (∑ i ∈ s, z i).snd = ∑ i ∈ s, (z i).snd :=
  map_sum (orthogonalSumSnd W W') z s
theorem sum_orthogonalSumMk {ι : Type} (s : Finset ι) (f : ι → W) (g : ι → W') :
    ∑ i ∈ s, orthogonalSumMk (f i) (g i) = orthogonalSumMk (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [← orthogonalSumMk_fst_snd (∑ i ∈ s, orthogonalSumMk (f i) (g i)), fst_sum, snd_sum]; rfl
theorem orthogonalSumProd_apply {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : A →L[ℝ] W) (g : A →L[ℝ] W')
    (z : A) : orthogonalSumProd f g z = orthogonalSumMk (f z) (g z) := rfl
theorem orthogonalSumFst_apply (z : OrthogonalSum W W') : orthogonalSumFst W W' z = z.fst := rfl
theorem orthogonalSumSnd_apply (z : OrthogonalSum W W') : orthogonalSumSnd W W' z = z.snd := rfl
theorem orthogonalSumProd_eq_comp_add_comp {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : A →L[ℝ] W) (g : A →L[ℝ] W') :
    orthogonalSumProd f g = orthogonalSumProd (ContinuousLinearMap.id ℝ W) 0 ∘L f + orthogonalSumProd 0 (ContinuousLinearMap.id ℝ W') ∘L g := by
  ext z; simp [orthogonalSumProd_apply, orthogonalSumMk_add]
theorem contDiffOn_orthogonalSumProd {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {U : Set RealFourSpace}
    {f : RealFourSpace → A →L[ℝ] W} {g : RealFourSpace → A →L[ℝ] W'} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (fun x => orthogonalSumProd (f x) (g x)) U := by
  have e : (fun x => orthogonalSumProd (f x) (g x)) = fun x =>
      orthogonalSumProd (ContinuousLinearMap.id ℝ W) 0 ∘L f x + orthogonalSumProd 0 (ContinuousLinearMap.id ℝ W') ∘L g x :=
    funext fun x => orthogonalSumProd_eq_comp_add_comp _ _
  rw [e]
  exact (contDiffOn_const.clm_comp hf).add (contDiffOn_const.clm_comp hg)
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

instance instAddCommGroupSmoothSections (κ : TransitionCocycle 𝒜 W) : AddCommGroup ↥κ.smoothSections := Submodule.addCommGroup _
instance instModuleSmoothSections (κ : TransitionCocycle 𝒜 W) : Module ℝ ↥κ.smoothSections := Submodule.module _

theorem indicatorTarget_mem_smoothSections (hCA : HasSmoothSectionCalculus) (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {f : 𝒜.LocalFamily W} (hf : κ.IsSmoothSection f) :
    𝒜.indicatorTarget f ∈ κ.smoothSections :=
  ⟨(hCA G κ κ).isSmoothSection_indicatorTarget hf, fun a x hx => by simp [FiniteAtlas.indicatorTarget, hx]⟩

theorem indicatorTarget_apply_of_mem {f : 𝒜.LocalFamily W} {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) : 𝒜.indicatorTarget f a x = f a x := by
  simp [FiniteAtlas.indicatorTarget, hx]

def sectionOfIsSmoothSection (hCA : HasSmoothSectionCalculus) (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (f : 𝒜.LocalFamily W) (hf : κ.IsSmoothSection f) : κ.smoothSections :=
  ⟨𝒜.indicatorTarget f, indicatorTarget_mem_smoothSections hCA G hf⟩

theorem sectionOfIsSmoothSection_apply (hCA : HasSmoothSectionCalculus) (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (f : 𝒜.LocalFamily W) (hf : κ.IsSmoothSection f)
    {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) : (sectionOfIsSmoothSection hCA G f hf).1 a x = f a x := indicatorTarget_apply_of_mem hx

theorem isSmoothSection_fst (hCA : HasSmoothSectionCalculus) (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {u : 𝒜.LocalFamily (OrthogonalSum W W')}
    (hu : (κ.orthogonalSum κ').IsSmoothSection u) : κ.IsSmoothSection fun a x => (u a x).fst :=
  (hCA G (κ.orthogonalSum κ') κ).isSmoothSection_map (hCA G κ κ').hom_orthogonalSumFst hu

theorem isSmoothSection_snd (hCA : HasSmoothSectionCalculus) (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {u : 𝒜.LocalFamily (OrthogonalSum W W')}
    (hu : (κ.orthogonalSum κ').IsSmoothSection u) : κ'.IsSmoothSection fun a x => (u a x).snd :=
  (hCA G (κ.orthogonalSum κ') κ').isSmoothSection_map (hCA G κ κ').hom_orthogonalSumSnd hu

theorem isSmoothSection_orthogonalSumMk (hCA : HasSmoothSectionCalculus) (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {u : 𝒜.LocalFamily W}
    {v : 𝒜.LocalFamily W'} (hu : κ.IsSmoothSection u) (hv : κ'.IsSmoothSection v) : (κ.orthogonalSum κ').IsSmoothSection fun a x => orthogonalSumMk (u a x) (v a x) :=
  (hCA G κ κ').isSmoothSection_pair hu hv

theorem isSmoothSection_zero (hCA : HasSmoothSectionCalculus) (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} : κ.IsSmoothSection fun _ _ => (0 : W) :=
  (hCA G κ κ).isSmoothSection_zero

theorem isSmoothSection_neg (hCA : HasSmoothSectionCalculus) (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {u : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) :
    κ.IsSmoothSection fun a x => -u a x := (hCA G κ κ).isSmoothSection_neg hu

theorem isSmoothSection_sub (hCA : HasSmoothSectionCalculus) (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {u v : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u)
    (hv : κ.IsSmoothSection v) : κ.IsSmoothSection fun a x => u a x - v a x := (hCA G κ κ).isSmoothSection_sub hu hv

theorem isSmoothSection_congr (hCA : HasSmoothSectionCalculus) (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {u v : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u)
    (h : 𝒜.EqOnTargets v u) : κ.IsSmoothSection v := (hCA G κ κ).isSmoothSection_congr hu h

theorem isSmoothSection_comp_of_isConstantBundleMap (hCA : HasSmoothSectionCalculus) (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {L : W →L[ℝ] W'}
    (hL : κ.IsConstantBundleMap κ' L) {u : 𝒜.LocalFamily W} (hu : κ.IsSmoothSection u) : κ'.IsSmoothSection fun a x => L (u a x) :=
  (hCA G κ κ').isSmoothSection_map hL hu

theorem isOrthogonalCocycle_left_of_orthogonalSum {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (h : (κ.orthogonalSum κ').IsOrthogonalCocycle) : κ.IsOrthogonalCocycle := by
  have key : ∀ a b x, κ a b x =
      (orthogonalSumFst W W') ∘L (κ.orthogonalSum κ' a b x) ∘L (orthogonalSumProd (ContinuousLinearMap.id ℝ W) 0) := by
    intro a b x; ext v; rfl
  refine ⟨fun a b => ?_, fun a b x hx v => ?_, fun a x hx => ?_, fun a b c x hx => ?_⟩
  · have e : κ a b = fun x =>
        (orthogonalSumFst W W') ∘L (κ.orthogonalSum κ' a b x) ∘L (orthogonalSumProd (ContinuousLinearMap.id ℝ W) 0) := funext (key a b)
    rw [e]
    exact contDiffOn_const.clm_comp ((h.contDiffOn a b).clm_comp contDiffOn_const)
  · have := h.norm_apply_eq a b x hx (orthogonalSumMk v 0)
    have e1 : ‖orthogonalSumMk (κ a b x v) (κ' a b x 0)‖ = ‖κ a b x v‖ := by
      rw [map_zero, WithLp.prod_norm_eq_of_L2]; simp [orthogonalSumMk_fst, orthogonalSumMk_snd]
    have e2 : ‖orthogonalSumMk v (0 : W')‖ = ‖v‖ := by
      rw [WithLp.prod_norm_eq_of_L2]; simp [orthogonalSumMk_fst, orthogonalSumMk_snd]
    rw [← e1, ← e2]; exact this
  · ext v
    have := congrArg (fun L : OrthogonalSum W W' →L[ℝ] OrthogonalSum W W' => (L (orthogonalSumMk v 0)).fst) (h.apply_self_eq_one a x hx)
    exact this
  · ext v
    have := congrArg (fun L : OrthogonalSum W W' →L[ℝ] OrthogonalSum W W' => (L (orthogonalSumMk v 0)).fst) (h.mul_comp_eq a b c x hx)
    exact this

theorem isOrthogonalCocycle_right_of_orthogonalSum {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (h : (κ.orthogonalSum κ').IsOrthogonalCocycle) : κ'.IsOrthogonalCocycle := by
  have key : ∀ a b x, κ' a b x =
      (orthogonalSumSnd W W') ∘L (κ.orthogonalSum κ' a b x) ∘L (orthogonalSumProd 0 (ContinuousLinearMap.id ℝ W')) := by
    intro a b x; ext v; rfl
  refine ⟨fun a b => ?_, fun a b x hx v => ?_, fun a x hx => ?_, fun a b c x hx => ?_⟩
  · have e : κ' a b = fun x =>
        (orthogonalSumSnd W W') ∘L (κ.orthogonalSum κ' a b x) ∘L (orthogonalSumProd 0 (ContinuousLinearMap.id ℝ W')) := funext (key a b)
    rw [e]
    exact contDiffOn_const.clm_comp ((h.contDiffOn a b).clm_comp contDiffOn_const)
  · have := h.norm_apply_eq a b x hx (orthogonalSumMk 0 v)
    have e1 : ‖orthogonalSumMk (κ a b x 0) (κ' a b x v)‖ = ‖κ' a b x v‖ := by
      rw [map_zero, WithLp.prod_norm_eq_of_L2]; simp [orthogonalSumMk_fst, orthogonalSumMk_snd]
    have e2 : ‖orthogonalSumMk (0 : W) v‖ = ‖v‖ := by
      rw [WithLp.prod_norm_eq_of_L2]; simp [orthogonalSumMk_fst, orthogonalSumMk_snd]
    rw [← e1, ← e2]; exact this
  · ext v
    have := congrArg (fun L : OrthogonalSum W W' →L[ℝ] OrthogonalSum W W' => (L (orthogonalSumMk 0 v)).snd) (h.apply_self_eq_one a x hx)
    exact this
  · ext v
    have := congrArg (fun L : OrthogonalSum W W' →L[ℝ] OrthogonalSum W W' => (L (orthogonalSumMk 0 v)).snd) (h.mul_comp_eq a b c x hx)
    exact this
end

section
variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem levelNorm_smul (σ : InnerProductScale S) (k : ℕ) (c : ℝ) (u : S) : σ.levelNorm k (c • u) = |c| * σ.levelNorm k u := by
  unfold InnerProductScale.levelNorm
  rw [LinearMap.map_smul₂, LinearMap.map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem abs_inner_zero_le_levelNorm_mul (σ : InnerProductScale S) (k : ℕ) (a u : S) : |σ.innerForm 0 a u| ≤ σ.levelNorm 0 a * σ.levelNorm k u := by
  have h1 : |σ.innerForm 0 a u| ≤ σ.levelNorm 0 a * σ.levelNorm 0 u := by
    let a' : σ.Level 0 := a
    let u' : σ.Level 0 := u
    have := abs_real_inner_le_norm a' u'
    have e1 : ‖a'‖ = σ.levelNorm 0 a := by rw [@norm_eq_sqrt_real_inner]; rfl
    have e2 : ‖u'‖ = σ.levelNorm 0 u := by rw [@norm_eq_sqrt_real_inner]; rfl
    rw [e1, e2] at this; exact this
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  exact Real.sqrt_le_sqrt (σ.inner_zero_le k u)

theorem isOrderZeroWithAdjoint_zero (σ : InnerProductScale S) (σ' : InnerProductScale S') : InnerProductScale.IsOrderZeroWithAdjoint σ σ' 0 0 :=
  ⟨fun u v => by simp, fun k => ⟨0, fun u => by simp [InnerProductScale.levelNorm]⟩,
    fun k => ⟨0, fun u => by simp [InnerProductScale.levelNorm]⟩⟩

theorem isOrderZeroWithAdjoint_smulRight (σ : InnerProductScale S) (σ' : InnerProductScale S') (a : S) (b : S') (ℓ : S →ₗ[ℝ] ℝ) (ℓ' : S' →ₗ[ℝ] ℝ)
    (hℓ : ∀ u, ℓ u = σ.innerForm 0 a u) (hℓ' : ∀ v, ℓ' v = σ'.innerForm 0 b v) :
    InnerProductScale.IsOrderZeroWithAdjoint σ σ' (ℓ.smulRight b) (ℓ'.smulRight a) := by
  refine ⟨fun u v => ?_, fun k => ⟨σ.levelNorm 0 a * σ'.levelNorm k b, fun u => ?_⟩,
    fun k => ⟨σ'.levelNorm 0 b * σ.levelNorm k a, fun v => ?_⟩⟩
  · simp only [LinearMap.smulRight_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hℓ, hℓ']
    rw [σ.inner_symm 0 u a]; ring
  · simp only [LinearMap.smulRight_apply]
    rw [levelNorm_smul, hℓ]
    have := abs_inner_zero_le_levelNorm_mul σ k a u
    calc |σ.innerForm 0 a u| * σ'.levelNorm k b ≤ (σ.levelNorm 0 a * σ.levelNorm k u) * σ'.levelNorm k b :=
          mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
      _ = _ := by ring
  · simp only [LinearMap.smulRight_apply]
    rw [levelNorm_smul, hℓ']
    have := abs_inner_zero_le_levelNorm_mul σ' k b v
    calc |σ'.innerForm 0 b v| * σ.levelNorm k a ≤ (σ'.levelNorm 0 b * σ'.levelNorm k v) * σ.levelNorm k a :=
          mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
      _ = _ := by ring

theorem adjoint_eq_zero_of_inner_range_eq_zero (σ : InnerProductScale S) (σ' : InnerProductScale S') {K : S →ₗ[ℝ] S'} {Ks : S' →ₗ[ℝ] S}
    (hadj : ∀ u v, σ'.innerForm 0 (K u) v = σ.innerForm 0 u (Ks v)) (y : S') (h : ∀ u, σ'.innerForm 0 (K u) y = 0) :
    Ks y = 0 :=
  σ.eq_zero_of_inner_self_eq_zero _ (by rw [← hadj]; exact h _)
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W'']

def IsOrderZeroOnCoordinateScales (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (K : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) (Ks : κ'.smoothSections →ₗ[ℝ] κ.smoothSections) :
    Prop := ∀ (σ : InnerProductScale κ.smoothSections) (σ' : InnerProductScale κ'.smoothSections), IsEquivalentToCoordinateNorm σ → IsEquivalentToCoordinateNorm σ' → ZerothInnerEqIntegral G σ → ZerothInnerEqIntegral G σ' →
  InnerProductScale.IsOrderZeroWithAdjoint σ σ' K Ks
def HasCoordinateL2Scale (G : OrthonormalFrameMetric 𝒜) (κ : TransitionCocycle 𝒜 W) : Prop := ∃ σ : InnerProductScale κ.smoothSections, IsEquivalentToCoordinateNorm σ ∧ ZerothInnerEqIntegral G σ

variable {G : OrthonormalFrameMetric 𝒜} {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ'' : TransitionCocycle 𝒜 W''}

theorem IsOrderZeroOnCoordinateScales.comp (hO : OrderZeroOperatorCalculus) (hs : HasCoordinateL2Scale G κ') {K : κ.smoothSections →ₗ[ℝ] κ'.smoothSections} {Ks : κ'.smoothSections →ₗ[ℝ] κ.smoothSections}
    {R : κ'.smoothSections →ₗ[ℝ] κ''.smoothSections} {Rs : κ''.smoothSections →ₗ[ℝ] κ'.smoothSections} (h1 : IsOrderZeroOnCoordinateScales G K Ks) (h2 : IsOrderZeroOnCoordinateScales G R Rs) :
    IsOrderZeroOnCoordinateScales G (R ∘ₗ K) (Ks ∘ₗ Rs) := fun σ σ'' c c'' l l'' => by
  obtain ⟨τ, hc, hl⟩ := hs
  exact (hO _ σ _ τ K Ks (h1 σ τ c hc l hl)).2.2.2.2.2 _ σ'' R Rs (h2 τ σ'' hc c'' hl l'')

theorem IsOrderZeroOnCoordinateScales.add (hO : OrderZeroOperatorCalculus) {K K' : κ.smoothSections →ₗ[ℝ] κ'.smoothSections} {Ks Ks' : κ'.smoothSections →ₗ[ℝ] κ.smoothSections}
    (h1 : IsOrderZeroOnCoordinateScales G K Ks) (h2 : IsOrderZeroOnCoordinateScales G K' Ks') : IsOrderZeroOnCoordinateScales G (K + K') (Ks + Ks') := fun σ σ' c c' l l' =>
  ((hO _ σ _ σ' K Ks (h1 σ σ' c c' l l')).2.2.2.2.1 K' Ks' (h2 σ σ' c c' l l')).1

theorem IsOrderZeroOnCoordinateScales.smul (hO : OrderZeroOperatorCalculus) (r : ℝ) {K : κ.smoothSections →ₗ[ℝ] κ'.smoothSections} {Ks : κ'.smoothSections →ₗ[ℝ] κ.smoothSections}
    (h : IsOrderZeroOnCoordinateScales G K Ks) : IsOrderZeroOnCoordinateScales G (r • K) (r • Ks) := fun σ σ' c c' l l' =>
  (hO _ σ _ σ' K Ks (h σ σ' c c' l l')).2.2.2.1 r

theorem IsOrderZeroOnCoordinateScales.zero : IsOrderZeroOnCoordinateScales G (0 : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) 0 := fun σ σ' _ _ _ _ => isOrderZeroWithAdjoint_zero σ σ'

theorem IsOrderZeroOnCoordinateScales.sum (hO : OrderZeroOperatorCalculus) {ι : Type} (s : Finset ι) {K : ι → κ.smoothSections →ₗ[ℝ] κ'.smoothSections}
    {Ks : ι → κ'.smoothSections →ₗ[ℝ] κ.smoothSections} (h : ∀ i ∈ s, IsOrderZeroOnCoordinateScales G (K i) (Ks i)) :
    IsOrderZeroOnCoordinateScales G (∑ i ∈ s, K i) (∑ i ∈ s, Ks i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IsOrderZeroOnCoordinateScales.zero : IsOrderZeroOnCoordinateScales G (0 : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) 0)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add hO (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem exists_isOrderZeroOnCoordinateScales_of_bundleMap (hD : BundleMapOrderZeroWithAdjoint) (G : OrthonormalFrameMetric 𝒜) (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) (L : 𝒜.LocalFamily (W →L[ℝ] W'))
    (hL : 𝒜.IsSmooth L) (hS : ∀ u, κ.IsSmoothSection u → κ'.IsSmoothSection fun a x => L a x (u a x)) :
    ∃ (K : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) (Ks : κ'.smoothSections →ₗ[ℝ] κ.smoothSections), (∀ u a x, (K u).1 a x = L a x (u.1 a x)) ∧
      (∀ v a, ∀ x ∈ 𝒜.chartTarget a, ∀ w, ⟪(Ks v).1 a x, w⟫ = ⟪v.1 a x, L a x w⟫) ∧ IsOrderZeroOnCoordinateScales G K Ks := by
  obtain ⟨K, Ks, h1, h2, h3⟩ := hD X 𝒜 G W W' κ κ' hκ hκ' L hL hS
  refine ⟨K, Ks, fun u a x => ?_, h2, h3⟩
  by_cases hx : x ∈ 𝒜.chartTarget a
  · exact h1 u a x hx
  · rw [(K u).2.2 a x hx, u.2.2 a x hx, map_zero]

theorem exists_isOrderZeroOnCoordinateScales_of_constantMap (hD : BundleMapOrderZeroWithAdjoint) (G : OrthonormalFrameMetric 𝒜) (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) (L : W →L[ℝ] W')
    (hS : ∀ u, κ.IsSmoothSection u → κ'.IsSmoothSection fun a x => L (u a x)) :
    ∃ (K : κ.smoothSections →ₗ[ℝ] κ'.smoothSections) (Ks : κ'.smoothSections →ₗ[ℝ] κ.smoothSections), (∀ u a x, (K u).1 a x = L (u.1 a x)) ∧
      (∀ v a, ∀ x ∈ 𝒜.chartTarget a, ∀ w, ⟪(Ks v).1 a x, w⟫ = ⟪v.1 a x, L w⟫) ∧ IsOrderZeroOnCoordinateScales G K Ks :=
  exists_isOrderZeroOnCoordinateScales_of_bundleMap hD G hκ hκ' (fun _ _ => L) (fun _ => contDiffOn_const) hS

theorem inner_zero_eq_of_zerothInnerEqIntegral {σ τ : InnerProductScale κ.smoothSections} (h1 : ZerothInnerEqIntegral G σ) (h2 : ZerothInnerEqIntegral G τ) : σ.innerForm 0 = τ.innerForm 0 := by
  ext u v; rw [h1, h2]
end

end ExtendedLinearizationAssembly
end MonopoleEquations
