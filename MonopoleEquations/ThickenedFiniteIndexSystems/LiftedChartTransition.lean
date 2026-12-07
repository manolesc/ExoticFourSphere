import MonopoleEquations.ThickenedFiniteIndexSystems.Thickening
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations.FrameTransitionCharts
open ParametrizedGaugeSystem

theorem det_eq_det_of_fst_apply_eq {r : ℕ} (A : (ℝ × RealCoordinateSpace r) →L[ℝ] (ℝ × RealCoordinateSpace r)) (B : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r)
    (h1 : ∀ x, (A x).1 = x.1) (h2 : ∀ u, B u = (A (0, u)).2) : A.det = B.det := by
  classical
  let b1 : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
  let b2 : Module.Basis (Fin r) ℝ (RealCoordinateSpace r) := (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
  have key : LinearMap.toMatrix (b1.prod b2) (b1.prod b2) (A : (ℝ × RealCoordinateSpace r) →ₗ[ℝ] (ℝ × RealCoordinateSpace r)) =
      Matrix.fromBlocks 1 0 (Matrix.of fun i _ => b2.repr (A (1, 0)).2 i)
        (LinearMap.toMatrix b2 b2 (B : RealCoordinateSpace r →ₗ[ℝ] RealCoordinateSpace r)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [LinearMap.toMatrix_apply, h1, h2, b1, Module.Basis.prod_apply]
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix (b1.prod b2), key, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
    LinearMap.det_toMatrix]

theorem det_fderiv_eq_det_fibreFderiv {r : ℕ} (T : ℝ × RealCoordinateSpace r → ℝ × RealCoordinateSpace r) (v : ℝ × RealCoordinateSpace r) (hT : DifferentiableAt ℝ T v)
    (h : ∀ᶠ w in 𝓝 v, (T w).1 = w.1) : (fderiv ℝ T v).det = (fibreFderiv (fun w => (T w).2) v).det := by
  apply det_eq_det_of_fst_apply_eq
  · intro x
    have h1 : HasFDerivAt (fun w => (T w).1) (ContinuousLinearMap.fst ℝ ℝ (RealCoordinateSpace r) ∘L fderiv ℝ T v) v :=
      hT.hasFDerivAt.fst
    have h2 : HasFDerivAt (fun w => (T w).1) (ContinuousLinearMap.fst ℝ ℝ (RealCoordinateSpace r)) v :=
      hasFDerivAt_fst.congr_of_eventuallyEq h
    exact congrArg (fun L : (ℝ × RealCoordinateSpace r) →L[ℝ] ℝ => L x) (h1.unique h2)
  · intro u
    have h0 : HasFDerivAt (fun u : RealCoordinateSpace r => (v.1, u)) (ContinuousLinearMap.inr ℝ ℝ (RealCoordinateSpace r)) v.2 :=
      hasFDerivAt_prodMk_right v.1 v.2
    have h1 : HasFDerivAt (fun u : RealCoordinateSpace r => (T (v.1, u)).2)
        (ContinuousLinearMap.snd ℝ ℝ (RealCoordinateSpace r) ∘L (fderiv ℝ T v ∘L ContinuousLinearMap.inr ℝ ℝ (RealCoordinateSpace r))) v.2 :=
      (HasFDerivAt.comp v.2 (g := T) hT.hasFDerivAt h0).snd
    unfold fibreFderiv
    rw [h1.fderiv]; rfl

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] {𝒢 : ParametrizedGaugeSystem X Y L L' G} {r : ℕ}

theorem exists_openPartialHomeomorph_of_isLiftedChart (hπ : Continuous 𝒢.toOrbitSpace) {V : Set (ℝ × RealCoordinateSpace r)} {ψ : ℝ × RealCoordinateSpace r → X} (h : 𝒢.IsLiftedChart V ψ)
    {v₀ : ℝ × RealCoordinateSpace r} (hv₀ : v₀ ∈ V) : ∃ φ : OpenPartialHomeomorph 𝒢.orbitZeroSet (ℝ × RealCoordinateSpace r), φ.target = V ∧
      ∀ v ∈ V, (φ.symm v).1 = 𝒢.toOrbitSpace (v.1, ψ v) := by
  classical
  let f : ℝ × RealCoordinateSpace r → 𝒢.orbitZeroSet := fun v =>
    if hv : v ∈ V then ⟨𝒢.toOrbitSpace (v.1, ψ v), mem_image_of_mem _ (h.mem_zeroSet v hv)⟩
    else ⟨𝒢.toOrbitSpace (v₀.1, ψ v₀), mem_image_of_mem _ (h.mem_zeroSet v₀ hv₀)⟩
  have hf : ∀ v ∈ V, (f v).1 = 𝒢.toOrbitSpace (v.1, ψ v) := fun v hv => by simp [f, hv]
  have hinj : InjOn f V := fun a ha b hb hab => h.injOn_toOrbitSpace ha hb (by
    show 𝒢.toOrbitSpace _ = 𝒢.toOrbitSpace _
    rw [← hf a ha, ← hf b hb, hab])
  have hc : ContinuousOn f V := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr ?_ (fun v hv => hf v hv)
    exact hπ.comp_continuousOn (continuousOn_fst.prodMk h.contDiffOn.continuousOn)
  have ho : IsOpenMap (V.domRestrict f) := by
    intro U hU
    have hO : IsOpen (Subtype.val '' U) := h.isOpen.isOpenMap_subtype_val U hU
    obtain ⟨O', hO', he⟩ := h.exists_isOpen_image_eq_inter _ (by rintro _ ⟨a, -, rfl⟩; exact a.2) hO
    have : V.domRestrict f '' U = Subtype.val ⁻¹' O' := by
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        have : 𝒢.toOrbitSpace (a.1.1, ψ a.1) ∈ O' ∩ 𝒢.orbitZeroSet := he ▸ ⟨a.1, ⟨a, ha, rfl⟩, rfl⟩
        show (f a.1).1 ∈ O'
        rw [hf _ a.2]; exact this.1
      · intro hy
        have : y.1 ∈ O' ∩ 𝒢.orbitZeroSet := ⟨hy, y.2⟩
        rw [← he] at this
        obtain ⟨_, ⟨a, ha, rfl⟩, e⟩ := this
        exact ⟨a, ha, Subtype.ext ((hf _ a.2).trans e)⟩
    rw [this]
    exact hO'.preimage continuous_subtype_val
  exact ⟨(OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f V) hc ho h.isOpen).symm,
    rfl, hf⟩

theorem contDiffOn_liftedChart_transition_and_det [CompleteSpace X] [CompleteSpace Y] [CompleteSpace L] [CompleteSpace L']
    [Fact LiftedChartTransitionsSmooth] (hv : 𝒢.IsAdmissible) {φ φ' : OpenPartialHomeomorph 𝒢.orbitZeroSet (ℝ × RealCoordinateSpace r)}
    {ψ ψ' : ℝ × RealCoordinateSpace r → X} (h : 𝒢.IsLiftedChart φ.target ψ) (h' : 𝒢.IsLiftedChart φ'.target ψ')
    (hs : ∀ v ∈ φ.target, (φ.symm v).1 = 𝒢.toOrbitSpace (v.1, ψ v))
    (hs' : ∀ v ∈ φ'.target, (φ'.symm v).1 = 𝒢.toOrbitSpace (v.1, ψ' v)) :
    ContDiffOn ℝ ∞ (φ' ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' φ'.source) ∧
    ∀ v ∈ φ.target ∩ φ.symm ⁻¹' φ'.source, ∃ A : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r, A.det ≠ 0 ∧
      (fderiv ℝ (φ' ∘ φ.symm) v).det = A.det ∧
      ∃ (g₀ : G) (ξ ξ' : ℝ × RealCoordinateSpace r → L) (η : RealCoordinateSpace r →L[ℝ] L), ContDiffAt ℝ ∞ ξ v ∧ ContDiffAt ℝ ∞ ξ' v ∧
        ξ v = 0 ∧ ξ' v = 0 ∧
        (∀ᶠ w in 𝓝 v, ψ' (φ' (φ.symm w)) = 𝒢.action w.1 (𝒢.expMap (ξ' w) * (𝒢.expMap (ξ w))⁻¹ * g₀) (ψ w)) ∧
        fibreFderiv ψ' (φ' (φ.symm v)) ∘L A =
          (𝒢.configurationAction g₀ : X →L[ℝ] X) ∘L fibreFderiv ψ v + 𝒢.infinitesimalAction v.1 (ψ' (φ' (φ.symm v))) ∘L η := by
  obtain ⟨τ, ho, hsm, hτ⟩ := (Fact.out : LiftedChartTransitionsSmooth) X Y L L' G 𝒢 hv r _ _ ψ ψ' h h'
  have hS : {v ∈ φ.target | ∃ v' ∈ φ'.target, 𝒢.toOrbitSpace (v'.1, ψ' v') = 𝒢.toOrbitSpace (v.1, ψ v)} =
      φ.target ∩ φ.symm ⁻¹' φ'.source := by
    ext v
    constructor
    · rintro ⟨hv, v', hv', e⟩
      refine ⟨hv, ?_⟩
      have : φ.symm v = φ'.symm v' := Subtype.ext (by rw [hs v hv, hs' v' hv', e])
      show φ.symm v ∈ φ'.source
      rw [this]; exact φ'.map_target hv'
    · rintro ⟨hv, hy⟩
      refine ⟨hv, _, φ'.map_source hy, ?_⟩
      rw [← hs' _ (φ'.map_source hy), φ'.left_inv hy, hs v hv]
  have hE : ∀ v ∈ {v ∈ φ.target | ∃ v' ∈ φ'.target, 𝒢.toOrbitSpace (v'.1, ψ' v') = 𝒢.toOrbitSpace (v.1, ψ v)},
      (φ' ∘ φ.symm) v = τ v := by
    rintro v ⟨hv, hv2⟩
    obtain ⟨h1, -, h3, -⟩ := hτ v hv hv2
    have : φ.symm v = φ'.symm (τ v) := Subtype.ext (by rw [hs v hv, hs' _ h1, h3])
    show φ' (φ.symm v) = τ v
    rw [this, φ'.right_inv h1]
  rw [← hS]
  refine ⟨hsm.congr hE, fun v hv => ?_⟩
  have hn := ho.mem_nhds hv
  have hEv : (φ' ∘ φ.symm) =ᶠ[𝓝 v] τ := Filter.mem_of_superset hn hE
  obtain ⟨-, -, -, h4, g₀, ξ, ξ', η, h5, h6, h7, h8, h9, h10⟩ := hτ v hv.1 hv.2
  have e0 : φ' (φ.symm v) = τ v := hE v hv
  refine ⟨_, h4, ?_, g₀, ξ, ξ', η, h5, h6, h7, h8, ?_, by rw [e0]; exact h10⟩
  · rw [hEv.fderiv_eq]
    apply det_fderiv_eq_det_fibreFderiv
    · exact (hsm.contDiffAt hn).differentiableAt (by simp)
    · filter_upwards [hn] with w hw using (hτ w hw.1 hw.2).2.1
  · filter_upwards [hEv, h9] with w h1 h2
    rw [← h2, ← h1]; rfl

end MonopoleEquations.FrameTransitionCharts
