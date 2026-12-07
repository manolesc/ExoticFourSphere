import MonopoleEquations.SectionSpacesAndFibreAlgebras.UniformDominationAndConvolution
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SectionMollification

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {L U : Set RealFourSpace} {ι : Type} {ρ : RealFourSpace → ℝ}

theorem uniformlyDominated_integralJetNormSq_apply [Fact LocalJetEstimates] (hL : IsCompact L) (hU : IsOpen U) (hLU : L ⊆ U) (k : ℕ)
    {c : RealFourSpace → W →L[ℝ] W'} (hc : ContDiffOn ℝ ∞ c U) {f : ι → RealFourSpace → W}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) :
    UniformlyDominated (fun i => integralJetNormSq L k fun x => c x (f i x)) fun i => integralJetNormSq L k (f i) := by
  obtain ⟨C, hC⟩ := ((Fact.out : LocalJetEstimates) W W' W L U k hL hU hLU).1 c hc
  exact UniformlyDominated.of_exists_le_mul (fun i => integralJetNormSq_nonneg _ _ _) ⟨C, fun i => integralJetNormSq_le_mul_of_forall_le hL
    ((continuousOn_jetNormSq k hU (hc.clm_apply (hf i))).mono hLU) ((continuousOn_jetNormSq k hU (hf i)).mono hLU)
    (hC _ (hf i))⟩

theorem uniformlyDominated_integralJetNormSq_smul [Fact LocalJetEstimates] (hL : IsCompact L) (hU : IsOpen U) (hLU : L ⊆ U) (k : ℕ)
    {c : RealFourSpace → ℝ} (hc : ContDiffOn ℝ ∞ c U) {f : ι → RealFourSpace → W}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) :
    UniformlyDominated (fun i => integralJetNormSq L k fun x => c x • f i x) fun i => integralJetNormSq L k (f i) :=
  uniformlyDominated_integralJetNormSq_apply hL hU hLU k (c := fun x => c x • ContinuousLinearMap.id ℝ W)
    (hc.smul contDiffOn_const) hf

theorem uniformlyDominated_integralJetNormSq_add [Fact LocalJetEstimates] (hL : IsCompact L) (k : ℕ) {f g : ι → RealFourSpace → W} {G : ι → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (h1 : UniformlyDominated (fun i => integralJetNormSq L k (f i)) G) (h2 : UniformlyDominated (fun i => integralJetNormSq L k (g i)) G) :
    UniformlyDominated (fun i => integralJetNormSq L k fun x => f i x + g i x) G :=
  (UniformlyDominated.of_le fun i => (((Fact.out : LocalJetEstimates) W W W L Set.univ k hL isOpen_univ
    (Set.subset_univ _)).2.2.2.2 (f i) (g i) (hf i).contDiffOn (hg i).contDiffOn).2.2.1).uniformlyDominated_trans
    ((h1.const_mul zero_le_two).add (h2.const_mul zero_le_two))

theorem contDiff_convolve_rescaledMollifier [Fact MollifierConvolutionEstimates] (hρ : IsMollifierProfile ρ) (hL : IsCompact L) (n : ℕ) {f : RealFourSpace → W}
    (hf : f ∈ smoothVanishingOff W L) : ContDiff ℝ ∞ (convolve (rescaledMollifier ρ n) f) :=
  (((Fact.out : MollifierConvolutionEstimates) W ρ L hρ hL).1 n f hf.1 (smoothVanishingOff.tsupport_subset hL.isClosed hf)).1

theorem convolve_mem_smoothVanishingOff_cthickening [Fact MollifierConvolutionEstimates] (hρ : IsMollifierProfile ρ) (hL : IsCompact L) (n : ℕ) {f : RealFourSpace → W}
    (hf : f ∈ smoothVanishingOff W L) :
    convolve (rescaledMollifier ρ n) f ∈ smoothVanishingOff W (Metric.cthickening (1 / ((n : ℝ) + 1)) L ∪ L) := by
  refine ⟨contDiff_convolve_rescaledMollifier hρ hL n hf, fun x hx => ?_⟩
  by_contra h
  exact hx (Or.inl ((((Fact.out : MollifierConvolutionEstimates) W ρ L hρ hL).1 n f hf.1
    (smoothVanishingOff.tsupport_subset hL.isClosed hf)).2 (subset_tsupport _ h)))

theorem smoothVanishingOff.mono {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {L L' : Set RealFourSpace} (h : L ⊆ L')
    {f : RealFourSpace → A} (hf : f ∈ smoothVanishingOff A L) : f ∈ smoothVanishingOff A L' := ⟨hf.1, fun x hx => hf.2 x fun h' => hx (h h')⟩

theorem integralJetNormSq_le_univ_of_mem_smoothVanishingOff {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {K L : Set RealFourSpace}
    (hL : IsCompact L) (k : ℕ) {f : RealFourSpace → A} (hf : f ∈ smoothVanishingOff A L) : integralJetNormSq K k f ≤ integralJetNormSq Set.univ k f :=
  integralJetNormSq_le_univ_of_hasCompactSupport k hf.1 (smoothVanishingOff.hasCompactSupport hL hf)

theorem uniformlyDominated_integralJetNormSq_convolve [Fact MollifierConvolutionEstimates] (hρ : IsMollifierProfile ρ) (hL : IsCompact L) (k : ℕ) (n : ι → ℕ)
    {f : ι → RealFourSpace → W} (hf : ∀ i, f i ∈ smoothVanishingOff W L) :
    UniformlyDominated (fun i => integralJetNormSq L k (convolve (rescaledMollifier ρ (n i)) (f i))) fun i => integralJetNormSq L k (f i) := by
  obtain ⟨C, hC⟩ := ((Fact.out : MollifierConvolutionEstimates) W ρ L hρ hL).2.1 k
  exact UniformlyDominated.of_exists_le_mul (fun i => integralJetNormSq_nonneg _ _ _) ⟨C, fun i =>
    (integralJetNormSq_le_univ_of_mem_smoothVanishingOff (hL.cthickening.union hL) k (convolve_mem_smoothVanishingOff_cthickening hρ hL _ (hf i))).trans
    (hC _ _ (hf i).1 (smoothVanishingOff.tsupport_subset hL.isClosed (hf i)))⟩

theorem uniformlyDominated_integralJetNormSq_convolve_zero [Fact MollifierConvolutionEstimates] (hρ : IsMollifierProfile ρ) (hL : IsCompact L) (k n : ℕ)
    {f : ι → RealFourSpace → W} (hf : ∀ i, f i ∈ smoothVanishingOff W L) :
    UniformlyDominated (fun i => integralJetNormSq L k (convolve (rescaledMollifier ρ n) (f i))) fun i => integralJetNormSq L 0 (f i) := by
  obtain ⟨C, hC⟩ := ((Fact.out : MollifierConvolutionEstimates) W ρ L hρ hL).2.2.1 n k
  exact UniformlyDominated.of_exists_le_mul (fun i => integralJetNormSq_nonneg _ _ _) ⟨C, fun i =>
    (integralJetNormSq_le_univ_of_mem_smoothVanishingOff (hL.cthickening.union hL) k (convolve_mem_smoothVanishingOff_cthickening hρ hL _ (hf i))).trans
    (hC _ (hf i).1 (smoothVanishingOff.tsupport_subset hL.isClosed (hf i)))⟩

theorem uniformlyDominated_convolve_sub_self [Fact MollifierConvolutionEstimates] (hρ : IsMollifierProfile ρ) (hL : IsCompact L) {f : RealFourSpace → W}
    (hf : f ∈ smoothVanishingOff W L) :
    UniformlyDominated (fun n : ℕ => integralJetNormSq L 0 (convolve (rescaledMollifier ρ n) f - f)) fun n => (1 / ((n : ℝ) + 1)) ^ 2 := by
  obtain ⟨C, hC⟩ := ((Fact.out : MollifierConvolutionEstimates) W ρ L hρ hL).2.2.2.1
  refine UniformlyDominated.of_exists_le_mul (fun i => by positivity) ⟨C * integralJetNormSq L 1 f, fun n =>
    (integralJetNormSq_le_univ_of_mem_smoothVanishingOff (hL.cthickening.union hL) 0 (Submodule.sub_mem _ (convolve_mem_smoothVanishingOff_cthickening hρ hL _ hf)
      (smoothVanishingOff.mono Set.subset_union_right hf))).trans
    ((hC n _ hf.1 (smoothVanishingOff.tsupport_subset hL.isClosed hf)).trans (le_of_eq ?_))⟩
  field_simp

theorem uniformlyDominated_firstOrderOp_convolve_commutator [Fact MollifierConvolutionEstimates] [Fact FirstOrderCommutatorEstimate] (hρ : IsMollifierProfile ρ) (hL : IsCompact L)
    {L' : Set RealFourSpace} (hL' : IsCompact L') {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'} {b : RealFourSpace → W →L[ℝ] W'}
    (ha : a ∈ smoothVanishingOff _ L') (hb : b ∈ smoothVanishingOff _ L') (k : ℕ) (n : ι → ℕ)
    {f : ι → RealFourSpace → W} (hf : ∀ i, f i ∈ smoothVanishingOff W L) :
    UniformlyDominated (fun i => integralJetNormSq L k (firstOrderOp a b (convolve (rescaledMollifier ρ (n i)) (f i)) -
      convolve (rescaledMollifier ρ (n i)) (firstOrderOp a b (f i)))) fun i => integralJetNormSq L k (f i) := by
  obtain ⟨C, hC⟩ := (Fact.out : FirstOrderCommutatorEstimate) W W' ρ L k a b hρ hL ha.1 (smoothVanishingOff.hasCompactSupport hL' ha) hb.1
    (smoothVanishingOff.hasCompactSupport hL' hb)
  refine UniformlyDominated.of_exists_le_mul (fun i => integralJetNormSq_nonneg _ _ _) ⟨C, fun i =>
    (integralJetNormSq_le_univ_of_mem_smoothVanishingOff (hL.cthickening.union hL) k (Submodule.sub_mem _ ?_ (convolve_mem_smoothVanishingOff_cthickening hρ hL _ ?_))).trans
    (hC _ _ (hf i).1 (smoothVanishingOff.tsupport_subset hL.isClosed (hf i)))⟩
  · exact firstOrderOp_mem_smoothVanishingOff (hL.cthickening.union hL).isClosed isOpen_univ (Set.subset_univ _)
      ha.1.contDiffOn hb.1.contDiffOn (convolve_mem_smoothVanishingOff_cthickening hρ hL _ (hf i))
  · exact firstOrderOp_mem_smoothVanishingOff hL.isClosed isOpen_univ (Set.subset_univ _)
      ha.1.contDiffOn hb.1.contDiffOn (hf i)

def localizedMollification (α β ρ : RealFourSpace → ℝ) (n : ℕ) (u : RealFourSpace → W) : RealFourSpace → W :=
  fun x => α x • convolve (rescaledMollifier ρ n) (fun y => β y • u y) x

theorem localizedMollification_mem_smoothVanishingOff [Fact MollifierConvolutionEstimates] (hρ : IsMollifierProfile ρ) (hL : IsCompact L) (hU : IsOpen U) (hLU : L ⊆ U)
    {α β : RealFourSpace → ℝ} (hα : α ∈ smoothVanishingOff ℝ L) (hβ : β ∈ smoothVanishingOff ℝ L) (n : ℕ) {u : RealFourSpace → W}
    (hu : ContDiffOn ℝ ∞ u U) : localizedMollification α β ρ n u ∈ smoothVanishingOff W L :=
  smul_mem_smoothVanishingOff hL.isClosed hU hLU hα
    (contDiff_convolve_rescaledMollifier hρ hL n (smul_mem_smoothVanishingOff hL.isClosed hU hLU hβ hu)).contDiffOn

theorem uniformlyDominated_localizedMollification [Fact MollifierConvolutionEstimates] [Fact LocalJetEstimates] (hρ : IsMollifierProfile ρ) (hL : IsCompact L) (hU : IsOpen U)
    (hLU : L ⊆ U) {α β : RealFourSpace → ℝ} (hα : α ∈ smoothVanishingOff ℝ L) (hβ : β ∈ smoothVanishingOff ℝ L) (k : ℕ) (n : ι → ℕ)
    {u : ι → RealFourSpace → W} (hu : ∀ i, ContDiffOn ℝ ∞ (u i) U) :
    UniformlyDominated (fun i => integralJetNormSq L k (localizedMollification α β ρ (n i) (u i))) fun i => integralJetNormSq L k (u i) :=
  have hg := fun i => smul_mem_smoothVanishingOff hL.isClosed hU hLU hβ (hu i)
  (uniformlyDominated_integralJetNormSq_smul hL hU hLU k hα.1.contDiffOn fun i => (contDiff_convolve_rescaledMollifier hρ hL (n i) (hg i)).contDiffOn).uniformlyDominated_trans
    ((uniformlyDominated_integralJetNormSq_convolve hρ hL k n hg).uniformlyDominated_trans (uniformlyDominated_integralJetNormSq_smul hL hU hLU k hβ.1.contDiffOn hu))

theorem uniformlyDominated_localizedMollification_by_zeroth [Fact MollifierConvolutionEstimates] [Fact LocalJetEstimates] (hρ : IsMollifierProfile ρ) (hL : IsCompact L)
    (hU : IsOpen U) (hLU : L ⊆ U) {α β : RealFourSpace → ℝ} (hα : α ∈ smoothVanishingOff ℝ L) (hβ : β ∈ smoothVanishingOff ℝ L) (k n : ℕ)
    {u : ι → RealFourSpace → W} (hu : ∀ i, ContDiffOn ℝ ∞ (u i) U) :
    UniformlyDominated (fun i => integralJetNormSq L k (localizedMollification α β ρ n (u i))) fun i => integralJetNormSq L 0 (u i) :=
  have hg := fun i => smul_mem_smoothVanishingOff hL.isClosed hU hLU hβ (hu i)
  (uniformlyDominated_integralJetNormSq_smul hL hU hLU k hα.1.contDiffOn fun i => (contDiff_convolve_rescaledMollifier hρ hL n (hg i)).contDiffOn).uniformlyDominated_trans
    ((uniformlyDominated_integralJetNormSq_convolve_zero hρ hL k n hg).uniformlyDominated_trans (uniformlyDominated_integralJetNormSq_smul hL hU hLU 0 hβ.1.contDiffOn hu))

theorem uniformlyDominated_localizedMollification_sub_sq_smul [Fact MollifierConvolutionEstimates] [Fact LocalJetEstimates] (hρ : IsMollifierProfile ρ) (hL : IsCompact L)
    (hU : IsOpen U) (hLU : L ⊆ U) {χ : RealFourSpace → ℝ} (hχ : χ ∈ smoothVanishingOff ℝ L) {u : RealFourSpace → W}
    (hu : ContDiffOn ℝ ∞ u U) :
    UniformlyDominated (fun n : ℕ => integralJetNormSq L 0 (localizedMollification χ χ ρ n u - fun x => χ x ^ 2 • u x))
      fun n => (1 / ((n : ℝ) + 1)) ^ 2 := by
  have hg := smul_mem_smoothVanishingOff hL.isClosed hU hLU hχ hu
  have h := (uniformlyDominated_integralJetNormSq_smul hL hU hLU 0 hχ.1.contDiffOn fun n =>
    ((contDiff_convolve_rescaledMollifier hρ hL n hg).sub hg.1).contDiffOn).uniformlyDominated_trans (uniformlyDominated_convolve_sub_self hρ hL hg)
  convert h using 3 with n
  funext x
  simp only [localizedMollification, Pi.sub_apply, smul_sub, smul_smul, sq]

def cutoffCommutator (a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W') (χ : RealFourSpace → ℝ) (x : RealFourSpace) : W →L[ℝ] W' :=
  a x ∘L ContinuousLinearMap.smulRightL ℝ RealFourSpace W (fderiv ℝ χ x)

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] in
theorem cutoffCommutator_mem_smoothVanishingOff (hL : IsClosed L) {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'} (ha : ContDiff ℝ ∞ a)
    {χ : RealFourSpace → ℝ} (hχ : χ ∈ smoothVanishingOff ℝ L) : cutoffCommutator a χ ∈ smoothVanishingOff (W →L[ℝ] W') L := by
  refine ⟨ha.clm_comp ((ContinuousLinearMap.smulRightL ℝ RealFourSpace W).contDiff.comp
    (hχ.1.fderiv_right (m := ∞) (by simp))), fun x hx => ?_⟩
  unfold cutoffCommutator
  rw [(eventuallyEq_zero_of_not_mem hL hχ.2 hx).fderiv_eq]
  simp

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ W'] in
theorem firstOrderOp_smul {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'} {b : RealFourSpace → W →L[ℝ] W'} {χ : RealFourSpace → ℝ}
    {u : RealFourSpace → W} {x : RealFourSpace} (hχ : DifferentiableAt ℝ χ x) (hu : DifferentiableAt ℝ u x) :
    firstOrderOp a b (fun y => χ y • u y) x = χ x • firstOrderOp a b u x + cutoffCommutator a χ x (u x) := by
  simp only [firstOrderOp, cutoffCommutator, fderiv_fun_smul hχ hu, map_add, map_smul, smul_add,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRightL_apply_apply]
  abel

theorem uniformlyDominated_firstOrderOp_localizedMollification_sub [Fact MollifierConvolutionEstimates] [Fact LocalJetEstimates] [Fact FirstOrderCommutatorEstimate] (hρ : IsMollifierProfile ρ)
    (hL : IsCompact L) (hU : IsOpen U) (hLU : L ⊆ U) {L' : Set RealFourSpace} (hL' : IsCompact L')
    {a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W'} {b : RealFourSpace → W →L[ℝ] W'}
    (ha : a ∈ smoothVanishingOff _ L') (hb : b ∈ smoothVanishingOff _ L') {χ : RealFourSpace → ℝ} (hχ : χ ∈ smoothVanishingOff ℝ L) (k : ℕ) (n : ι → ℕ)
    {u : ι → RealFourSpace → W} (hu : ∀ i, ContDiffOn ℝ ∞ (u i) U) {w : ι → RealFourSpace → W'}
    (hw : ∀ i, ContDiffOn ℝ ∞ (w i) U) (huw : ∀ i, ∀ x ∈ L, w i x = firstOrderOp a b (u i) x) :
    UniformlyDominated (fun i => integralJetNormSq L k (firstOrderOp a b (localizedMollification χ χ ρ (n i) (u i)) - localizedMollification χ χ ρ (n i) (w i)))
      fun i => integralJetNormSq L k (u i) := by
  have hg := fun i => smul_mem_smoothVanishingOff hL.isClosed hU hLU hχ (hu i)
  have hc := cutoffCommutator_mem_smoothVanishingOff hL.isClosed ha.1 hχ
  have hcu := fun i => apply_mem_smoothVanishingOff hL.isClosed hU hLU hc (hu i)
  have hDg := fun i => firstOrderOp_mem_smoothVanishingOff hL.isClosed isOpen_univ (Set.subset_univ _)
      ha.1.contDiffOn hb.1.contDiffOn (hg i)
  have hcv := fun i => contDiff_convolve_rescaledMollifier hρ hL (n i) (hg i)
  have d0 := uniformlyDominated_integralJetNormSq_smul hL hU hLU k hχ.1.contDiffOn hu
  have d1 := (uniformlyDominated_integralJetNormSq_apply hL hU hLU k hc.1.contDiffOn fun i => (hcv i).contDiffOn).uniformlyDominated_trans
    ((uniformlyDominated_integralJetNormSq_convolve hρ hL k n hg).uniformlyDominated_trans d0)
  have s2 := fun i => (contDiffOn_univ.1 (contDiffOn_firstOrderOp isOpen_univ ha.1.contDiffOn hb.1.contDiffOn
    (hcv i).contDiffOn)).sub (contDiff_convolve_rescaledMollifier hρ hL (n i) (hDg i))
  have d2 := (uniformlyDominated_integralJetNormSq_smul hL hU hLU k hχ.1.contDiffOn fun i => (s2 i).contDiffOn).uniformlyDominated_trans
    ((uniformlyDominated_firstOrderOp_convolve_commutator hρ hL hL' ha hb k n hg).uniformlyDominated_trans d0)
  have s3 := fun i => contDiff_convolve_rescaledMollifier hρ hL (n i) (hcu i)
  have d3 := (uniformlyDominated_integralJetNormSq_smul hL hU hLU k hχ.1.contDiffOn fun i => (s3 i).contDiffOn).uniformlyDominated_trans
    ((uniformlyDominated_integralJetNormSq_convolve hρ hL k n hcu).uniformlyDominated_trans (uniformlyDominated_integralJetNormSq_apply hL hU hLU k hc.1.contDiffOn hu))
  have d := uniformlyDominated_integralJetNormSq_add hL k (fun i => hc.1.clm_apply (hcv i))
    (fun i => (hχ.1.smul (s2 i)).add (hχ.1.smul (s3 i))) d1
    (uniformlyDominated_integralJetNormSq_add hL k (fun i => hχ.1.smul (s2 i)) (fun i => hχ.1.smul (s3 i)) d2 d3)
  convert d using 3 with i
  funext x
  have e1 : firstOrderOp a b (fun y => χ y • u i y) = fun y => χ y • w i y + cutoffCommutator a χ y (u i y) := by
    funext y
    by_cases hy : y ∈ L
    · rw [firstOrderOp_smul (hχ.1.differentiable (by simp) y)
        (((hu i).contDiffAt (hU.mem_nhds (hLU hy))).differentiableAt (by simp)), huw i y hy]
    · rw [(hDg i).2 y hy, hχ.2 y hy, hc.2 y hy]; simp
  have e2 := convolve_add (continuous_rescaledMollifier hρ (n i)) hL (smul_mem_smoothVanishingOff hL.isClosed hU hLU hχ (hw i)) (hcu i) x
  have e3 := firstOrderOp_smul (a := a) (b := b) (hχ.1.differentiable (by simp) x)
    ((hcv i).differentiable (by simp) x)
  rw [← e1] at e2
  show firstOrderOp a b (fun y => χ y • _) x - χ x • _ = _
  rw [e3]
  simp only [Pi.smul_apply', e2, smul_sub, smul_add]
  abel

end SectionMollification
end MonopoleEquations
