import MonopoleEquations.ThickenedFiniteIndexSystems.LiftedChartTransition
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations.FrameTransitionCharts
open ParametrizedGaugeSystem EquivariantKernelBundle

variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup H] [NormedSpace ℝ H]
  (Θ : EquivariantKernelBundle X Y G Λ H) (𝒢 : ParametrizedGaugeSystem X Y L L' G) {r : ℕ}

def frameTransition (t : ℝ) (z z' : X × Λ) (φ φ' : RealCoordinateSpace r →L[ℝ] Λ) : StandardInnerSpaceEnd r :=
  Θ.frameCoordinates t φ ∘L (Θ.extensionAction (Classical.epsilon fun g => z = (Θ.toGaugeSystem 𝒢).action t g z') : Λ →L[ℝ] Λ) ∘L φ'

variable {Θ 𝒢}
theorem extensionAction_eq_of_action_eq (hv : (Θ.toGaugeSystem 𝒢).IsAdmissible) {t : ℝ} {z : X × Λ} (hz : (t, z) ∈ (Θ.toGaugeSystem 𝒢).domain) {g g' : G}
    (h : (Θ.toGaugeSystem 𝒢).action t g z = (Θ.toGaugeSystem 𝒢).action t g' z) : Θ.extensionAction g = Θ.extensionAction g' := by
  have h1 : (Θ.toGaugeSystem 𝒢).action t (g'⁻¹ * g) z = z := by
    rw [hv.act_mul, h, ← hv.act_mul, inv_mul_cancel, hv.act_one]
  have h2 := (hv.actsTrivially_of_act_eq_self t z _ hz h1).1
  have h3 : Θ.extensionAction (g'⁻¹ * g) = 1 := by
    ext ξ
    exact congrArg Prod.snd (h2 t (z.1, ξ))
  rw [map_mul, map_inv, inv_mul_eq_one] at h3
  exact h3.symm

theorem frameTransition_eq_of_eq_action (hv : (Θ.toGaugeSystem 𝒢).IsAdmissible) {t : ℝ} {z z' : X × Λ} (hz : (t, z') ∈ (Θ.toGaugeSystem 𝒢).domain) {g : G}
    (h : z = (Θ.toGaugeSystem 𝒢).action t g z') (φ φ' : RealCoordinateSpace r →L[ℝ] Λ) :
    frameTransition Θ 𝒢 t z z' φ φ' = Θ.frameCoordinates t φ ∘L (Θ.extensionAction g : Λ →L[ℝ] Λ) ∘L φ' := by
  have h1 := Classical.epsilon_spec (p := fun g => z = (Θ.toGaugeSystem 𝒢).action t g z') ⟨g, h⟩
  unfold frameTransition
  rw [extensionAction_eq_of_action_eq hv hz (h1.symm.trans h)]

theorem extensionAction_mul (g h : G) : (Θ.extensionAction (g * h) : Λ →L[ℝ] Λ) = (Θ.extensionAction g : Λ →L[ℝ] Λ) ∘L (Θ.extensionAction h : Λ →L[ℝ] Λ) := by
  rw [map_mul]; rfl

theorem extensionAction_inv (g : G) : (Θ.extensionAction g⁻¹ : Λ →L[ℝ] Λ) = ContinuousLinearMap.inverse (Θ.extensionAction g : Λ →L[ℝ] Λ) := by
  rw [map_inv, ContinuousLinearMap.inverse_equiv]; rfl

variable [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L] [CompleteSpace L'] [CompleteSpace Λ]
  [CompleteSpace H]

theorem frameTransition_mem_unitary_and_comp [Fact OrthonormalFrameProperties] (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (hv : (Θ.toGaugeSystem 𝒢).IsAdmissible) {t : ℝ}
    {z z' : X × Λ} (hz : (t, z') ∈ (Θ.toGaugeSystem 𝒢).domain) {g : G} (h : z = (Θ.toGaugeSystem 𝒢).action t g z')
    {φ φ' : RealCoordinateSpace r →L[ℝ] Λ} (hφ : Θ.IsOrthonormalKernelFrame t z.1 φ) (hφ' : Θ.IsOrthonormalKernelFrame t z'.1 φ') :
    frameTransition Θ 𝒢 t z z' φ φ' ∈ unitary (StandardInnerSpaceEnd r) ∧
      (Θ.extensionAction g : Λ →L[ℝ] Λ) ∘L φ' = φ ∘L frameTransition Θ 𝒢 t z z' φ φ' := by
  have F := ((Fact.out : OrthonormalFrameProperties) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ).2.1
  rw [frameTransition_eq_of_eq_action hv hz h]
  subst h
  have h1 := ((F t z'.1 φ' hz.1 hφ').2.2.2.1 g).1
  exact (F t _ φ (hΘ.action_mem_domain t z'.1 g hz.1) hφ).2.2.2.2.2 _ h1

theorem apply_frameCoordinates_eq [Fact OrthonormalFrameProperties] (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) {t : ℝ} {z : X × Λ}
    (hz : (t, z) ∈ (Θ.toGaugeSystem 𝒢).zeroSet) {φ : RealCoordinateSpace r →L[ℝ] Λ} (hφ : Θ.IsOrthonormalKernelFrame t z.1 φ) :
    φ (Θ.frameCoordinates t φ z.2) = z.2 :=
  ((((Fact.out : OrthonormalFrameProperties) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ).2.1 t z.1 φ hz.1.1 hφ).2.1 z.2
    (congrArg Prod.snd hz.2)).1

theorem frameTransition_mul_frameTransition [Fact OrthonormalFrameProperties] (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (hv : (Θ.toGaugeSystem 𝒢).IsAdmissible) {t : ℝ}
    {z z' z'' : X × Λ} (hz' : (t, z') ∈ (Θ.toGaugeSystem 𝒢).domain) (hz'' : (t, z'') ∈ (Θ.toGaugeSystem 𝒢).domain) {g g' : G}
    (h : z = (Θ.toGaugeSystem 𝒢).action t g z') (h' : z' = (Θ.toGaugeSystem 𝒢).action t g' z'')
    {φ φ' φ'' : RealCoordinateSpace r →L[ℝ] Λ} (hφ' : Θ.IsOrthonormalKernelFrame t z'.1 φ') (hφ'' : Θ.IsOrthonormalKernelFrame t z''.1 φ'') :
    frameTransition Θ 𝒢 t z z' φ φ' * frameTransition Θ 𝒢 t z' z'' φ' φ'' = frameTransition Θ 𝒢 t z z'' φ φ'' := by
  have h2 : z = (Θ.toGaugeSystem 𝒢).action t (g * g') z'' := by rw [hv.act_mul, ← h', h]
  have h3 := (frameTransition_mem_unitary_and_comp h𝒢 hΘ hv hz'' h' hφ' hφ'').2
  rw [frameTransition_eq_of_eq_action hv hz' h, frameTransition_eq_of_eq_action hv hz'' h2, extensionAction_mul, ContinuousLinearMap.comp_assoc, h3]
  rfl

theorem frameCoordinates_eq_frameTransition_apply [Fact OrthonormalFrameProperties] (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (hv : (Θ.toGaugeSystem 𝒢).IsAdmissible) {t : ℝ}
    {z z' : X × Λ} (hz' : (t, z') ∈ (Θ.toGaugeSystem 𝒢).zeroSet) {g : G}
    (h : z = (Θ.toGaugeSystem 𝒢).action t g z') {φ φ' : RealCoordinateSpace r →L[ℝ] Λ} (hφ' : Θ.IsOrthonormalKernelFrame t z'.1 φ') :
    Θ.frameCoordinates t φ z.2 = frameTransition Θ 𝒢 t z z' φ φ' (Θ.frameCoordinates t φ' z'.2) := by
  rw [frameTransition_eq_of_eq_action hv hz'.1 h]
  show _ = Θ.frameCoordinates t φ (Θ.extensionAction g (φ' (Θ.frameCoordinates t φ' z'.2)))
  rw [apply_frameCoordinates_eq h𝒢 hΘ hz' hφ', h]; rfl

theorem contDiffAt_extensionAction_expMap (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ξ ξ' : E → L}
    {v : E} (h : ContDiffAt ℝ ∞ ξ v) (h' : ContDiffAt ℝ ∞ ξ' v) (g₀ : G) :
    ContDiffAt ℝ ∞ (fun w => (Θ.extensionAction (𝒢.expMap (ξ' w) * (𝒢.expMap (ξ w))⁻¹ * g₀) : Λ →L[ℝ] Λ)) v := by
  simp only [extensionAction_mul, extensionAction_inv]
  refine ContDiffAt.clm_comp (ContDiffAt.clm_comp (hΘ.contDiff_extensionAction_expMap.contDiffAt.comp v h') ?_) contDiffAt_const
  exact (contDiffAt_map_inverse (Θ.extensionAction (𝒢.expMap (ξ v)))).comp v
    (f := fun w => (Θ.extensionAction (𝒢.expMap (ξ w)) : Λ →L[ℝ] Λ)) (hΘ.contDiff_extensionAction_expMap.contDiffAt.comp v h)

theorem contDiff_frameCoordinates [Fact OrthonormalFrameProperties] (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) :
    ContDiff ℝ ∞ fun p : ℝ × (RealCoordinateSpace r →L[ℝ] Λ) => Θ.frameCoordinates p.1 p.2 :=
  ((Fact.out : OrthonormalFrameProperties) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ).2.2.1

theorem contDiffAt_frameCoordinates_comp [Fact OrthonormalFrameProperties] (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) {f : ℝ × RealCoordinateSpace r → RealCoordinateSpace r →L[ℝ] Λ}
    {v : ℝ × RealCoordinateSpace r} (hf : ContDiffAt ℝ ∞ f v) : ContDiffAt ℝ ∞ (fun w => Θ.frameCoordinates w.1 (f w)) v := by
  have h1 := contDiff_frameCoordinates h𝒢 hΘ
  generalize @EquivariantKernelBundle.frameCoordinates X Y G Λ H _ _ _ _ _ _ _ _ _ Θ r = c at h1 ⊢
  have h2 : ContDiffAt ℝ ∞ (fun w : ℝ × RealCoordinateSpace r => (w.1, f w)) v := contDiffAt_fst.prodMk hf
  exact ContDiffAt.comp v h1.contDiffAt h2

variable (Θ 𝒢) in
structure IsFramedOrientedChart (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (T : (Θ.toGaugeSystem 𝒢).orbitZeroSet → ℝ)
    (φ : OpenPartialHomeomorph (Θ.toGaugeSystem 𝒢).orbitZeroSet (ℝ × RealCoordinateSpace r)) (ψ : ℝ × RealCoordinateSpace r → X × Λ)
    (fr : ℝ × RealCoordinateSpace r → RealCoordinateSpace r →L[ℝ] Λ) : Prop where
  isLiftedChart : (Θ.toGaugeSystem 𝒢).IsLiftedChart φ.target ψ
  contDiffOn_frame : ContDiffOn ℝ ∞ fr φ.target
  isOrthonormalKernelFrame : ∀ v ∈ φ.target, Θ.IsOrthonormalKernelFrame v.1 (ψ v).1 (fr v)
  isPositivelyOriented : Θ.IsPositivelyOriented 𝒢 R φ.target ψ fr
  symm_fst_eq_toOrbitSpace : ∀ v ∈ φ.target, (φ.symm v).1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace (v.1, ψ v)
  chart_fst_eq_time : ∀ y ∈ φ.source, (φ y).1 = T y

variable {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0} {T : (Θ.toGaugeSystem 𝒢).orbitZeroSet → ℝ}
  {φ φ' : OpenPartialHomeomorph (Θ.toGaugeSystem 𝒢).orbitZeroSet (ℝ × RealCoordinateSpace r)} {ψ ψ' : ℝ × RealCoordinateSpace r → X × Λ}
  {fr fr' : ℝ × RealCoordinateSpace r → RealCoordinateSpace r →L[ℝ] Λ}

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L] [CompleteSpace L'] [CompleteSpace Λ]
  [CompleteSpace H] in
theorem IsFramedOrientedChart.mem_zeroSet_isFrame_of_mem_source (h : IsFramedOrientedChart Θ 𝒢 R T φ ψ fr) {y} (hy : y ∈ φ.source) : (T y, ψ (φ y)) ∈ (Θ.toGaugeSystem 𝒢).zeroSet ∧
    Θ.IsOrthonormalKernelFrame (T y) (ψ (φ y)).1 (fr (φ y)) ∧ y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace (T y, ψ (φ y)) := by
  rw [← h.chart_fst_eq_time y hy]
  refine ⟨h.isLiftedChart.mem_zeroSet _ (φ.map_source hy), h.isOrthonormalKernelFrame _ (φ.map_source hy), ?_⟩
  rw [← h.symm_fst_eq_toOrbitSpace _ (φ.map_source hy), φ.left_inv hy]

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L] [CompleteSpace L'] [CompleteSpace Λ]
  [CompleteSpace H] in
theorem IsFramedOrientedChart.param_symm_eq_fst (h : IsFramedOrientedChart Θ 𝒢 R T φ ψ fr) {v} (hv : v ∈ φ.target) : T (φ.symm v) = v.1 := by
  rw [← h.chart_fst_eq_time _ (φ.map_target hv), φ.right_inv hv]

theorem IsFramedOrientedChart.exists_action_eq [Fact OrbitMapOpenSeparated] (hv : (Θ.toGaugeSystem 𝒢).IsAdmissible) (h : IsFramedOrientedChart Θ 𝒢 R T φ ψ fr) (h' : IsFramedOrientedChart Θ 𝒢 R T φ' ψ' fr')
    {y} (hy : y ∈ φ.source) (hy' : y ∈ φ'.source) :
    ∃ g, ψ (φ y) = (Θ.toGaugeSystem 𝒢).action (T y) g (ψ' (φ' y)) :=
  ((((Fact.out : OrbitMapOpenSeparated) _ _ _ _ _ _ hv).2.2.1 _ _).1 ((h'.mem_zeroSet_isFrame_of_mem_source hy').2.2.symm.trans (h.mem_zeroSet_isFrame_of_mem_source hy).2.2)).2

theorem IsFramedOrientedChart.contDiffOn_frameTransition_comp_symm [Fact LiftedChartTransitionsSmooth] [Fact OrthonormalFrameProperties] (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r)
    (hv : (Θ.toGaugeSystem 𝒢).IsAdmissible) (h : IsFramedOrientedChart Θ 𝒢 R T φ ψ fr) (h' : IsFramedOrientedChart Θ 𝒢 R T φ' ψ' fr') :
    ContDiffOn ℝ ∞ ((fun y => frameTransition Θ 𝒢 (T y) (ψ' (φ' y)) (ψ (φ y)) (fr' (φ' y)) (fr (φ y))) ∘ φ.symm)
      (φ.target ∩ φ.symm ⁻¹' φ'.source) := by
  obtain ⟨hsm, hτ⟩ := contDiffOn_liftedChart_transition_and_det hv h.isLiftedChart h'.isLiftedChart h.symm_fst_eq_toOrbitSpace h'.symm_fst_eq_toOrbitSpace
  intro v hvS
  obtain ⟨A, -, -, g₀, ξ, ξ', η, h5, h6, -, -, h9, -⟩ := hτ v hvS
  have hn : φ.target ∩ φ.symm ⁻¹' φ'.source ∈ 𝓝 v :=
    (φ.isOpen_inter_preimage_symm φ'.open_source).mem_nhds hvS
  apply ContDiffAt.contDiffWithinAt
  have h1 : ContDiffAt ℝ ∞ (fun w => fr' ((φ' ∘ φ.symm) w)) v :=
    ContDiffAt.comp (g := fr') (f := φ' ∘ φ.symm) v
      (h'.contDiffOn_frame.contDiffAt (φ'.open_target.mem_nhds (φ'.map_source hvS.2))) (hsm.contDiffAt hn)
  have h2 : ContDiffAt ℝ ∞ (fun w : ℝ × RealCoordinateSpace r => Θ.frameCoordinates w.1 (fr' ((φ' ∘ φ.symm) w))) v :=
    contDiffAt_frameCoordinates_comp h𝒢 hΘ h1
  have h3 := h2.clm_comp ((contDiffAt_extensionAction_expMap hΘ h5 h6 g₀).clm_comp
    (h.contDiffOn_frame.contDiffAt (φ.open_target.mem_nhds hvS.1)))
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hn, h9] with w hw h9
  show frameTransition Θ 𝒢 (T (φ.symm w)) _ (ψ (φ (φ.symm w))) _ (fr (φ (φ.symm w))) = _
  rw [h.param_symm_eq_fst hw.1, φ.right_inv hw.1, frameTransition_eq_of_eq_action hv (h.isLiftedChart.mem_zeroSet w hw.1).1 h9]
  rfl

theorem IsFramedOrientedChart.det_fderiv_mul_det_frameTransition_pos [Fact LiftedChartTransitionsSmooth] [Fact PositiveFramedChartsCompatible] (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r)
    (hv : (Θ.toGaugeSystem 𝒢).IsAdmissible) (hR : 𝒢.InvariantOrientation 0 R) (h : IsFramedOrientedChart Θ 𝒢 R T φ ψ fr) (h' : IsFramedOrientedChart Θ 𝒢 R T φ' ψ' fr')
    {y} (hy : y ∈ φ.source) (hy' : y ∈ φ'.source) :
    0 < (fderiv ℝ (φ' ∘ φ.symm) (φ y)).det *
      (frameTransition Θ 𝒢 (T y) (ψ' (φ' y)) (ψ (φ y)) (fr' (φ' y)) (fr (φ y))).det := by
  obtain ⟨-, hτ⟩ := contDiffOn_liftedChart_transition_and_det hv h.isLiftedChart h'.isLiftedChart h.symm_fst_eq_toOrbitSpace h'.symm_fst_eq_toOrbitSpace
  obtain ⟨A, h1, h2, g₀, ξ, ξ', η, -, -, h7, h8, h9, h10⟩ := hτ (φ y)
    ⟨φ.map_source hy, by show φ.symm (φ y) ∈ φ'.source; rwa [φ.left_inv hy]⟩
  have h9 := h9.self_of_nhds
  rw [h7, h8, hv.exp_zero, inv_one, one_mul, one_mul] at h9
  have b := h.isLiftedChart.isBasis_fibreDeriv _ (φ.map_source hy)
  have b' := h'.isLiftedChart.isBasis_fibreDeriv _ (φ'.map_source hy')
  have p := h.isPositivelyOriented _ (φ.map_source hy)
  have p' := h'.isPositivelyOriented _ (φ'.map_source hy')
  have f' := (h'.mem_zeroSet_isFrame_of_mem_source hy').2.1
  rw [φ.left_inv hy, h.chart_fst_eq_time y hy] at h9 h10
  rw [h.chart_fst_eq_time y hy] at b p
  rw [h'.chart_fst_eq_time y hy'] at b' p'
  rw [h2, frameTransition_eq_of_eq_action hv (h.mem_zeroSet_isFrame_of_mem_source hy).1.1 h9]
  rw [h9] at b' p' f' h10
  exact (Fact.out : PositiveFramedChartsCompatible) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ R hR (T y, ψ (φ y)) g₀ _ _ _ _ A η
    (h.mem_zeroSet_isFrame_of_mem_source hy).1 b b' (h.mem_zeroSet_isFrame_of_mem_source hy).2.1 f' h1 h10 p p'

theorem IsFramedOrientedChart.contDiffOn_frameCoordinates_comp_symm [Fact OrthonormalFrameProperties] (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (h : IsFramedOrientedChart Θ 𝒢 R T φ ψ fr) :
    ContDiffOn ℝ ∞ ((fun y => Θ.frameCoordinates (T y) (fr (φ y)) (ψ (φ y)).2) ∘ φ.symm) φ.target := by
  have h2 : ContDiffOn ℝ ∞ (fun w : ℝ × RealCoordinateSpace r => Θ.frameCoordinates w.1 (fr w)) φ.target :=
    fun w hw => (contDiffAt_frameCoordinates_comp h𝒢 hΘ (h.contDiffOn_frame.contDiffAt (φ.open_target.mem_nhds hw))).contDiffWithinAt
  refine (h2.clm_apply h.isLiftedChart.contDiffOn.snd).congr fun w hw => ?_
  show Θ.frameCoordinates (T (φ.symm w)) (fr (φ (φ.symm w))) (ψ (φ (φ.symm w))).2 = _
  rw [h.param_symm_eq_fst hw, φ.right_inv hw]

end MonopoleEquations.FrameTransitionCharts
