import MonopoleEquations.ConnectionsAndCurvature.FramesAndConnections
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace Frame
variable {A A' A'' W : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A']
  [NormedSpace ℝ A'] [NormedAddCommGroup A''] [NormedSpace ℝ A'']
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U U' : Set RealFourSpace} {x : RealFourSpace}

theorem IsSmoothOn.mono (h : e.IsSmoothOn U) (hU : IsOpen U') (hs : U' ⊆ U) : e.IsSmoothOn U' := ⟨hU, h.contDiffOn.mono hs, fun y hy => h.isInvertible y (hs hy)⟩
theorem isSmoothOn_flat (hU : IsOpen U) : flat.IsSmoothOn U := ⟨hU, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩
theorem IsSmoothOn.differentiableAt (h : e.IsSmoothOn U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    DifferentiableAt ℝ f x := (hf.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt (by simp)
theorem IsSmoothOn.contDiffAt (h : e.IsSmoothOn U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ f x := hf.contDiffAt (h.isOpen.mem_nhds hx)
theorem apply_eq_sum_basisVector (e : Frame) (x v : RealFourSpace) : e x v = ∑ i, v i • e.basisVector i x := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v]
  simp [map_sum, map_smul, basisVector]
theorem IsSmoothOn.contDiffOn_basisVector (h : e.IsSmoothOn U) (i : Fin 4) : ContDiffOn ℝ ∞ (e.basisVector i) U := h.contDiffOn.clm_apply contDiffOn_const
theorem IsSmoothOn.contDiffOn_coframe (h : e.IsSmoothOn U) : ContDiffOn ℝ ∞ e.coframe U := by
  intro y hy
  obtain ⟨M, hM⟩ := h.isInvertible y hy
  have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (e y) := hM ▸ contDiffAt_map_inverse M
  exact (h1.comp y (h.contDiffAt h.contDiffOn hy)).contDiffWithinAt
theorem IsSmoothOn.coframe_apply_frame (h : e.IsSmoothOn U) (hx : x ∈ U) (v : RealFourSpace) : e.coframe x (e x v) = v := by
  obtain ⟨M, hM⟩ := h.isInvertible x hx
  rw [Frame.coframe, ← hM, ContinuousLinearMap.inverse_equiv]; simp
theorem IsSmoothOn.frame_apply_coframe (h : e.IsSmoothOn U) (hx : x ∈ U) (v : RealFourSpace) : e x (e.coframe x v) = v := by
  obtain ⟨M, hM⟩ := h.isInvertible x hx
  rw [Frame.coframe, ← hM, ContinuousLinearMap.inverse_equiv]; simp
theorem IsSmoothOn.contDiffOn_directionalDeriv (h : e.IsSmoothOn U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (e.directionalDeriv i f) U := (hf.fderiv_of_isOpen h.isOpen (m := ∞) (by simp)).clm_apply (h.contDiffOn_basisVector i)
theorem directionalDeriv_congr {f g : RealFourSpace → A} (h : f =ᶠ[𝓝 x] g) (i : Fin 4) : e.directionalDeriv i f x = e.directionalDeriv i g x := by
  unfold directionalDeriv; rw [h.fderiv_eq]
theorem eqOn_directionalDeriv (hU : IsOpen U) {f g : RealFourSpace → A} (h : Set.EqOn f g U) (i : Fin 4) :
    Set.EqOn (e.directionalDeriv i f) (e.directionalDeriv i g) U := fun _ hy => directionalDeriv_congr (Filter.eventuallyEq_of_mem (hU.mem_nhds hy) h) i
@[simp] theorem directionalDeriv_const (a : A) (i : Fin 4) : e.directionalDeriv i (fun _ => a) x = 0 := by simp [directionalDeriv]
theorem directionalDeriv_add {f g : RealFourSpace → A} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 4) :
    e.directionalDeriv i (fun y => f y + g y) x = e.directionalDeriv i f x + e.directionalDeriv i g x := by
  unfold directionalDeriv; rw [fderiv_fun_add hf hg]; rfl
theorem directionalDeriv_sub {f g : RealFourSpace → A} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 4) :
    e.directionalDeriv i (fun y => f y - g y) x = e.directionalDeriv i f x - e.directionalDeriv i g x := by
  unfold directionalDeriv; rw [fderiv_fun_sub hf hg]; rfl
theorem directionalDeriv_neg (f : RealFourSpace → A) (i : Fin 4) : e.directionalDeriv i (fun y => -f y) x = -e.directionalDeriv i f x := by
  unfold directionalDeriv; rw [fderiv_fun_neg]; rfl
theorem directionalDeriv_const_smul (a : ℝ) (f : RealFourSpace → A) (i : Fin 4) :
    e.directionalDeriv i (fun y => a • f y) x = a • e.directionalDeriv i f x := by
  unfold directionalDeriv
  by_cases ha : a = 0
  · subst ha; simp
  · have := invertibleOfNonzero ha
    show fderiv ℝ (a • f) x _ = _
    rw [fderiv_const_smul_of_invertible]; rfl
theorem directionalDeriv_smul {φ : RealFourSpace → ℝ} {f : RealFourSpace → A} (hφ : DifferentiableAt ℝ φ x) (hf : DifferentiableAt ℝ f x)
    (i : Fin 4) : e.directionalDeriv i (fun y => φ y • f y) x = e.directionalDeriv i φ x • f x + φ x • e.directionalDeriv i f x := by
  simp [directionalDeriv, fderiv_fun_smul hφ hf, add_comm]
theorem directionalDeriv_sum {ι : Type} (s : Finset ι) {f : ι → RealFourSpace → A} (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x)
    (i : Fin 4) : e.directionalDeriv i (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, e.directionalDeriv i (f a) x := by
  simp [directionalDeriv, fderiv_fun_sum hf]
theorem directionalDeriv_continuousLinearMap (L : A →L[ℝ] A') {f : RealFourSpace → A} (hf : DifferentiableAt ℝ f x) (i : Fin 4) :
    e.directionalDeriv i (fun y => L (f y)) x = L (e.directionalDeriv i f x) := by
  unfold directionalDeriv
  rw [show (fun y => L (f y)) = L ∘ f from rfl, (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]; rfl
theorem directionalDeriv_bilinear (B : A →L[ℝ] A' →L[ℝ] A'') {f : RealFourSpace → A} {g : RealFourSpace → A'} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 4) :
    e.directionalDeriv i (fun y => B (f y) (g y)) x = B (e.directionalDeriv i f x) (g x) + B (f x) (e.directionalDeriv i g x) := by
  simp [directionalDeriv, B.fderiv_of_bilinear hf hg, add_comm]
theorem directionalDeriv_clm_apply {L : RealFourSpace → (A →L[ℝ] A')} {f : RealFourSpace → A} (hL : DifferentiableAt ℝ L x)
    (hf : DifferentiableAt ℝ f x) (i : Fin 4) :
    e.directionalDeriv i (fun y => L y (f y)) x = e.directionalDeriv i L x (f x) + L x (e.directionalDeriv i f x) := by
  simp [directionalDeriv, fderiv_clm_apply hL hf, add_comm]
theorem directionalDeriv_clm_comp {L : RealFourSpace → (A' →L[ℝ] A'')} {K : RealFourSpace → (A →L[ℝ] A')} (hL : DifferentiableAt ℝ L x)
    (hK : DifferentiableAt ℝ K x) (i : Fin 4) :
    e.directionalDeriv i (fun y => L y ∘L K y) x = e.directionalDeriv i L x ∘L K x + L x ∘L e.directionalDeriv i K x := by
  simp [directionalDeriv, fderiv_clm_comp hL hK, add_comm]
theorem directionalDeriv_mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f g : RealFourSpace → R}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 4) :
    e.directionalDeriv i (fun y => f y * g y) x = e.directionalDeriv i f x * g x + f x * e.directionalDeriv i g x := by
  unfold directionalDeriv; rw [fderiv_fun_mul' hf hg]; simp [add_comm]
theorem directionalDeriv_inner {f g : RealFourSpace → W} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i : Fin 4) : e.directionalDeriv i (fun y => ⟪f y, g y⟫) x = ⟪e.directionalDeriv i f x, g x⟫ + ⟪f x, e.directionalDeriv i g x⟫ := by
  unfold directionalDeriv; rw [fderiv_inner_apply ℝ hf hg, add_comm]
theorem directionalDeriv_comp {F : A → A'} {f : RealFourSpace → A} (hF : DifferentiableAt ℝ F (f x))
    (hf : DifferentiableAt ℝ f x) (i : Fin 4) :
    e.directionalDeriv i (fun y => F (f y)) x = fderiv ℝ F (f x) (e.directionalDeriv i f x) := by
  unfold directionalDeriv
  rw [show (fun y => F (f y)) = F ∘ f from rfl, fderiv_comp x hF hf]; rfl
theorem directionalDeriv_piLp_apply {ι : Type} [Fintype ι] {f : RealFourSpace → PiLp 2 (fun _ : ι => W)}
    (hf : DifferentiableAt ℝ f x) (i : Fin 4) (j : ι) :
    e.directionalDeriv i f x j = e.directionalDeriv i (fun y => f y j) x := (directionalDeriv_continuousLinearMap (e := e) (piLpProj W j) hf i).symm
theorem directionalDeriv_pi_apply {ι : Type} [Fintype ι] {f : RealFourSpace → ι → A} (hf : DifferentiableAt ℝ f x) (i : Fin 4)
    (j : ι) : e.directionalDeriv i f x j = e.directionalDeriv i (fun y => f y j) x := (directionalDeriv_continuousLinearMap (e := e) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => A) j) hf i).symm
end Frame

section
variable {A W : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
  {ι : Type} [Fintype ι]
theorem contDiffOn_piLp_iff {f : E → PiLp 2 (fun _ : ι => W)} :
    ContDiffOn ℝ ∞ f U ↔ ∀ j, ContDiffOn ℝ ∞ (fun y => f y j) U := contDiffOn_piLp 2
theorem contDiffOn_toLp {f : E → ι → W} (hf : ∀ j, ContDiffOn ℝ ∞ (fun y => f y j) U) :
    ContDiffOn ℝ ∞ (fun y => (WithLp.toLp 2 (f y) : PiLp 2 (fun _ : ι => W))) U := (contDiffOn_piLp 2).2 fun j => by simpa using hf j
theorem contDiffOn_piLpCLM {f : E → ι → (A →L[ℝ] W)} (hf : ∀ j, ContDiffOn ℝ ∞ (fun y => f y j) U) :
    ContDiffOn ℝ ∞ (fun y => piLpCLM (f y)) U := by
  classical
  have : (fun y => piLpCLM (f y)) = fun y => ∑ j, ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => W)).symm.toContinuousLinearMap ∘L ContinuousLinearMap.single ℝ (fun _ : ι => W) j) ∘L f y j := by
    funext y; ext a k
    simp [piLpCLM, Pi.single_apply]
  rw [this]
  exact ContDiffOn.sum fun j _ => contDiffOn_const.clm_comp (hf j)
end
end MonopoleEquations
