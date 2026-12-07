import MonopoleEquations.BubblingCompactness.InducedConnectionSmoothAction
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace InducedConnectionSectionLimits
open SmoothLocalConvergenceGaugeFields

theorem isOpen_setOf_isInvertible : IsOpen {M : RealFourSpace →L[ℝ] RealFourSpace | M.IsInvertible} := by
  have : {M : RealFourSpace →L[ℝ] RealFourSpace | M.IsInvertible} = range ((↑) : (RealFourSpace ≃L[ℝ] RealFourSpace) → RealFourSpace →L[ℝ] RealFourSpace) := by
    ext M; rfl
  rw [this]; exact ContinuousLinearEquiv.isOpen

section
variable {ι : Type} {l : Ultrafilter ι} {U : Set RealFourSpace} {e : ι → Frame} {e' : Frame}
  [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]

theorem tendstoSmoothLocally_basisVector (he : TendstoSmoothLocally (l : Filter ι) U e e') (i : Fin 4) :
    TendstoSmoothLocally (l : Filter ι) U (fun n => (e n).basisVector i) (e'.basisVector i) :=
  (he.continuousLinearMap (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single i 1))).congr_of_forall_eq
    (fun _ _ => by simp [Frame.basisVector]) (fun _ => by simp [Frame.basisVector])

theorem tendstoSmoothLocally_directionalDeriv {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (he : TendstoSmoothLocally (l : Filter ι) U e e') (i : Fin 4) {u : ι → RealFourSpace → W} {u' : RealFourSpace → W}
    (hu : TendstoSmoothLocally (l : Filter ι) U u u') :
    TendstoSmoothLocally (l : Filter ι) U (fun n => (e n).directionalDeriv i (u n)) (e'.directionalDeriv i u') :=
  ((tendstoSmoothLocally_fderiv hu).bilinear (ContinuousLinearMap.apply ℝ W).flip (tendstoSmoothLocally_basisVector he i)).congr_of_forall_eq
    (fun _ _ => by simp [Frame.directionalDeriv]) (fun _ => by simp [Frame.directionalDeriv])

theorem tendstoSmoothLocally_coframe (he : TendstoSmoothLocally (l : Filter ι) U e e') (he' : e'.IsSmoothOn U) :
    TendstoSmoothLocally (l : Filter ι) U (fun n => (e n).coframe) e'.coframe :=
  he.comp_contDiffOn isOpen_setOf_isInvertible
    (fun _ hM => (ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse hM).contDiffWithinAt)
    (fun x hx => he'.isInvertible x hx)

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {Γ : ι → Connection W} {Γ' : Connection W}

theorem tendstoSmoothLocally_covariantDerivAlong (he : TendstoSmoothLocally (l : Filter ι) U e e')
    (hΓ : ∀ i, TendstoSmoothLocally (l : Filter ι) U (fun n x => Γ n x i) (fun x => Γ' x i)) (i : Fin 4)
    {u : ι → RealFourSpace → W} {u' : RealFourSpace → W} (hu : TendstoSmoothLocally (l : Filter ι) U u u') :
    TendstoSmoothLocally (l : Filter ι) U (fun n => covariantDerivAlong (e n) (Γ n) i (u n)) (covariantDerivAlong e' Γ' i u') :=
  ((tendstoSmoothLocally_directionalDeriv he i hu).add ((hΓ i).bilinear (ContinuousLinearMap.apply ℝ W).flip hu)).congr_of_forall_eq
    (fun _ _ => by simp [covariantDerivAlong]) (fun _ => by simp [covariantDerivAlong])

theorem tendstoSmoothLocally_iteratedCovariantDerivAlong (he : TendstoSmoothLocally (l : Filter ι) U e e')
    (hΓ : ∀ i, TendstoSmoothLocally (l : Filter ι) U (fun n x => Γ n x i) (fun x => Γ' x i)) (I : List (Fin 4))
    {u : ι → RealFourSpace → W} {u' : RealFourSpace → W} (hu : TendstoSmoothLocally (l : Filter ι) U u u') :
    TendstoSmoothLocally (l : Filter ι) U (fun n => iteratedCovariantDerivAlong (e n) (Γ n) I (u n)) (iteratedCovariantDerivAlong e' Γ' I u') := by
  induction I with
  | nil => exact hu
  | cons i I ih => exact tendstoSmoothLocally_covariantDerivAlong he hΓ i ih
end

section
variable {ι : Type} {l : Filter ι} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem uniformContDiffBound_mono {O B : Set RealFourSpace} {k k' : ℕ} {f : ι → RealFourSpace → W} (h : UniformContDiffBound l (fun _ => O) k f)
    (hB : IsOpen B) (hBO : B ⊆ O) (hk : k' ≤ k) : UniformContDiffBound l (fun _ => B) k' f := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun n hn => ⟨hB, hn.2.1.mono hBO, fun j hj y hy =>
    hn.2.2 j (hj.trans hk) y (hBO hy)⟩⟩

theorem uniformContDiffBound_of_locallyUniformContDiffBounded [Fact TendstoSmoothLocallyProperties] [FiniteDimensional ℝ W] {U K B : Set RealFourSpace} {f : ι → RealFourSpace → W}
    (hf : LocallyUniformContDiffBounded l U f) (hK : IsCompact K) (hKU : K ⊆ U) (hB : IsOpen B) (hBK : B ⊆ K) (k : ℕ) :
    UniformContDiffBound l (fun _ => B) k f := by
  obtain ⟨O, hO, hKO, hu⟩ := ((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U f (fun _ => 0)).2.1 l hf K hKU hK k
  exact uniformContDiffBound_mono hu hB (hBK.trans hKO) le_rfl
end

theorem uniformlyBoundedFrames_of_tendstoSmoothLocally [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] {ι : Type}
    {l : Ultrafilter ι} {U K B : Set RealFourSpace} {e : ι → Frame} {e' : Frame}
    (he : TendstoSmoothLocally (l : Filter ι) U e e') (he' : e'.IsSmoothOn U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hB : IsOpen B) (hBK : B ⊆ K) (hsm : ∀ᶠ n in (l : Filter ι), (e n).IsSmoothOn B) :
    UniformlyBoundedFrames (l : Filter ι) (fun _ => B) e := by
  intro k
  obtain ⟨C₁, h₁⟩ := uniformContDiffBound_of_locallyUniformContDiffBounded (locallyUniformContDiffBounded_of_tendstoSmoothLocally he) hK hKU hB hBK k
  obtain ⟨C₂, h₂⟩ := uniformContDiffBound_of_locallyUniformContDiffBounded (locallyUniformContDiffBounded_of_tendstoSmoothLocally (tendstoSmoothLocally_coframe he he')) hK hKU hB hBK 0
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [hsm, h₁, h₂] with n hs h1 h2
  refine ⟨hs, fun y hy => ⟨?_, fun j hj => (h1.2.2 j hj y hy).trans (le_max_left _ _)⟩⟩
  have := h2.2.2 0 le_rfl y hy
  rw [norm_iteratedFDeriv_zero] at this
  exact this.trans (le_max_right _ _)

end InducedConnectionSectionLimits
end MonopoleEquations
