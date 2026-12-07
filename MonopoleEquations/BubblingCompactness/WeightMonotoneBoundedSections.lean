import MonopoleEquations.BubblingCompactness.FieldSpinorCompactnessStatements
open scoped ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace BoundedSectionWeight
variable {ι W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem hasWeight_of_le_weight {F : FramedScaleFamily ι} {Γ : ι → Connection W} {u : ι → RealFourSpace → W} {w w' d : ℕ}
    (h1 : ∀ n d x t, F.jetBound n d x t → 1 ≤ t) (h : F.HasWeight Γ u w d) (hw : w ≤ w') : F.HasWeight Γ u w' d := by
  refine ⟨h.contDiffOn_connection, h.contDiffOn_section, fun k => ?_⟩
  obtain ⟨C, hC⟩ := h.norm_iteratedCovariantDeriv_le k
  refine ⟨max C 0, fun n x hx t hJ I hI => ?_⟩
  have ht := h1 _ _ _ _ hJ
  have ht0 : (0 : ℝ) ≤ t ^ (w + k) := pow_nonneg (by linarith) _
  calc ‖iteratedCovariantDerivAlong (F.frame n) (Γ n) I (u n) x‖ ≤ C * t ^ (w + k) := hC n x hx t hJ I hI
    _ ≤ max C 0 * t ^ (w + k) := mul_le_mul_of_nonneg_right (le_max_left _ _) ht0
    _ ≤ max C 0 * t ^ (w' + k) := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ ht (by omega)) (le_max_right _ _)

theorem uniformContDiffBound_zero_connection {F : FramedScaleFamily ι} (k : ℕ) : UniformContDiffBound ⊤ F.domain k (fun _ => (0 : Connection W)) := by
  refine ⟨0, eventually_top.2 fun n => ⟨(F.frame_isSmoothOn n).isOpen, contDiffOn_const, fun j _ y _ => ?_⟩⟩
  have : iteratedFDeriv ℝ j (0 : Connection W) = 0 := iteratedFDeriv_fun_zero
  simp [this]

theorem hasWeight_zero_of_uniformContDiffBound [Fact CovariantCoordinateBounds] {F : FramedScaleFamily ι} (h1 : ∀ n d x t, F.jetBound n d x t → 1 ≤ t)
    (hF : UniformlyBoundedFrames ⊤ F.domain F.frame) {s : ι → RealFourSpace → W} (hs : ∀ k, UniformContDiffBound ⊤ F.domain k s) :
    F.HasWeight (fun _ => (0 : Connection W)) s 0 0 := by
  refine ⟨fun n => contDiffOn_const, fun n => ?_, fun k => ?_⟩
  · obtain ⟨C, hC⟩ := hs 0
    exact (eventually_top.1 hC n).2.1
  have hI : ∀ I : List (Fin 4), ∃ C : ℝ, ∀ n, ∀ x ∈ F.domain n,
      ‖iteratedCovariantDerivAlong (F.frame n) (0 : Connection W) I (s n) x‖ ≤ C := fun I => by
    obtain ⟨C, hC⟩ := ((Fact.out : CovariantCoordinateBounds) ι W ⊤ F.domain F.frame hF).2.2 0 I (fun _ => 0) s
      (uniformContDiffBound_zero_connection _) (hs _)
    refine ⟨C, fun n x hx => ?_⟩
    have := (eventually_top.1 hC n).2.2 0 le_rfl x hx
    simpa using this
  choose B hB using hI
  obtain ⟨M, hM⟩ := ((List.finite_length_eq (Fin 4) k).image B).bddAbove
  refine ⟨max M 0, fun n x hx t hJ I hIk => ?_⟩
  have ht := h1 _ _ _ _ hJ
  have hBM : B I ≤ M := hM ⟨I, hIk, rfl⟩
  calc ‖iteratedCovariantDerivAlong (F.frame n) (0 : Connection W) I (s n) x‖ ≤ B I := hB I n x hx
    _ ≤ max M 0 * 1 := by rw [mul_one]; exact hBM.trans (le_max_left _ _)
    _ ≤ max M 0 * t ^ (0 + k) := mul_le_mul_of_nonneg_left (one_le_pow₀ ht) (le_max_right _ _)

theorem uniformContDiffBound_connectionCoeff [Fact CovariantCoordinateBounds] [Fact UniformContDiffBoundClosure] {F : FramedScaleFamily ι} (hF : UniformlyBoundedFrames ⊤ F.domain F.frame)
    (i j m : Fin 4) (k : ℕ) : UniformContDiffBound ⊤ F.domain k (fun n => (F.frame n).connectionCoeff i j m) := by
  have H := (Fact.out : UniformContDiffBoundClosure) ι RealFourSpace ℝ ℝ ℝ ⊤ F.domain
  have c := fun a b c' => ((Fact.out : CovariantCoordinateBounds) ι ℝ ⊤ F.domain F.frame hF).1 k |>.2.2 a b c'
  let L : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let L' : ℝ →L[ℝ] ℝ := (-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have h := H.2.2.1 k _ _ (H.2.2.1 k _ _ (H.2.2.2.1 k L _ (c i j m)) (H.2.2.2.1 k L' _ (c i m j)))
    (H.2.2.2.1 k L' _ (c j m i))
  refine H.1 k _ _ h (eventually_top.2 fun n x _ => ?_)
  simp only [L, L', Frame.connectionCoeff, _root_.smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul]
  ring

theorem directionalDeriv_mem_of_isClosed {e : Frame} {U : Set RealFourSpace} {N : Submodule ℝ W} (hN : IsClosed (N : Set W))
    (hU : IsOpen U) {f : RealFourSpace → W} (hf : ContDiffOn ℝ ∞ f U) (hm : ∀ x ∈ U, f x ∈ N) (i : Fin 4)
    {x : RealFourSpace} (hx : x ∈ U) : e.directionalDeriv i f x ∈ N := by
  have hd : DifferentiableAt ℝ f x :=
    (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  have hl : HasDerivAt (fun t : ℝ => f (x + t • e.basisVector i x)) (fderiv ℝ f x (e.basisVector i x)) 0 :=
    hd.hasFDerivAt.hasLineDerivAt (e.basisVector i x)
  have hc : Tendsto (fun t : ℝ => x + t • e.basisVector i x) (𝓝 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => x + t • e.basisVector i x := by fun_prop
    simpa using this.tendsto 0
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, x + t • e.basisVector i x ∈ U :=
    (hc.eventually (hU.mem_nhds hx)).filter_mono nhdsWithin_le_nhds
  refine hN.mem_of_tendsto hl.tendsto_slope_zero (hev.mono fun t ht => ?_)
  simp only [zero_add, zero_smul, add_zero]
  exact N.smul_mem _ (N.sub_mem (hm _ ht) (hm _ hx))

theorem iteratedCovariantDerivAlong_eq_zero_connection_and_mem [Fact CovariantDerivCommutatorIdentities] {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {Γ : Connection W}
    {N : Submodule ℝ W} (hΓ : ∀ x i, ∀ v ∈ N, Γ x i v = 0) {u : RealFourSpace → W}
    (hu : ContDiffOn ℝ ∞ u U) (hm : ∀ x, u x ∈ N) (I : List (Fin 4)) :
    ∀ x ∈ U, iteratedCovariantDerivAlong e Γ I u x = iteratedCovariantDerivAlong e 0 I u x ∧ iteratedCovariantDerivAlong e 0 I u x ∈ N.topologicalClosure := by
  have hcl : ∀ x i, ∀ v ∈ N.topologicalClosure, Γ x i v = 0 := fun x i v hv => by
    have : (N.topologicalClosure : Set W) ⊆ {v | Γ x i v = 0} := by
      rw [Submodule.topologicalClosure_coe]
      exact closure_minimal (fun v hv => hΓ x i v hv)
        (isClosed_eq (Γ x i).continuous continuous_const)
    exact this hv
  induction I with
  | nil => exact fun x _ => ⟨rfl, N.le_topologicalClosure (hm x)⟩
  | cons i I ih =>
    intro x hx
    have h0 := ((Fact.out : CovariantDerivCommutatorIdentities) W e U (0 : Connection W) u he contDiffOn_const hu).1 I
    have hev : iteratedCovariantDerivAlong e Γ I u =ᶠ[𝓝 x] iteratedCovariantDerivAlong e 0 I u :=
      Filter.eventuallyEq_of_mem (he.isOpen.mem_nhds hx) fun y hy => (ih y hy).1
    have hd : e.directionalDeriv i (iteratedCovariantDerivAlong e Γ I u) x = e.directionalDeriv i (iteratedCovariantDerivAlong e 0 I u) x := by
      simp only [Frame.directionalDeriv, hev.fderiv_eq]
    have hz : iteratedCovariantDerivAlong e 0 (i :: I) u x = e.directionalDeriv i (iteratedCovariantDerivAlong e 0 I u) x := by
      simp [iteratedCovariantDerivAlong, covariantDerivAlong]
    rw [hz]
    refine ⟨?_, directionalDeriv_mem_of_isClosed N.isClosed_topologicalClosure he.isOpen h0 (fun y hy => (ih y hy).2) i hx⟩
    simp only [iteratedCovariantDerivAlong, covariantDerivAlong]
    rw [hd, hcl x i _ (by rw [(ih x hx).1]; exact (ih x hx).2), add_zero]

end BoundedSectionWeight
open BoundedSectionWeight

theorem hasWeightMonotoneAndBoundedSections_holds [Fact CovariantCoordinateBounds] [Fact UniformContDiffBoundClosure] [Fact CovariantDerivCommutatorIdentities] : HasWeightMonotoneAndBoundedSections := by
  intro ι W _ _ F Γ h1
  refine ⟨fun u w w' d h hw => hasWeight_of_le_weight h1 h hw, fun hF => ⟨fun i j k => ?_, fun i j k => ?_,
    fun u hu hΓ hN => ?_⟩⟩
  · exact hasWeight_zero_of_uniformContDiffBound h1 hF fun m => ((Fact.out : CovariantCoordinateBounds) ι ℝ ⊤ F.domain F.frame hF).1 m |>.2.2 i j k
  · exact hasWeight_zero_of_uniformContDiffBound h1 hF fun m => uniformContDiffBound_connectionCoeff hF i j k m
  · obtain ⟨N, hm, hk⟩ := hN
    have h0 := hasWeight_zero_of_uniformContDiffBound h1 hF hu
    refine ⟨hΓ, h0.contDiffOn_section, fun k => ?_⟩
    obtain ⟨C, hC⟩ := h0.norm_iteratedCovariantDeriv_le k
    refine ⟨C, fun n x hx t hJ I hI => ?_⟩
    rw [(iteratedCovariantDerivAlong_eq_zero_connection_and_mem (F.frame_isSmoothOn n) (hk n) (h0.contDiffOn_section n) (hm n) I x hx).1]
    exact hC n x hx t hJ I hI

instance instFactHasWeightMonotoneAndBoundedSections [Fact CovariantCoordinateBounds] [Fact UniformContDiffBoundClosure] [Fact CovariantDerivCommutatorIdentities] :
    Fact HasWeightMonotoneAndBoundedSections := ⟨hasWeightMonotoneAndBoundedSections_holds⟩

end MonopoleEquations
