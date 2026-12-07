import MonopoleEquations.ProductDecompositionDegree.InfinitesimalActionProd
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ProductDecompositionProperties
open ParametrizedGaugeSystem ContinuousLinearMap

variable {X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [CompleteSpace X₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
  [NormedAddCommGroup L₁'] [NormedSpace ℝ L₁'] [CompleteSpace L₁']
  [NormedAddCommGroup Xb] [NormedSpace ℝ Xb] [CompleteSpace Xb]
  [NormedAddCommGroup Yb] [NormedSpace ℝ Yb] [CompleteSpace Yb]
  [NormedAddCommGroup Lb] [NormedSpace ℝ Lb] [CompleteSpace Lb]
  [NormedAddCommGroup Lb'] [NormedSpace ℝ Lb'] [CompleteSpace Lb']
  [NormedAddCommGroup Xs] [NormedSpace ℝ Xs] [CompleteSpace Xs]
  [NormedAddCommGroup Ys] [NormedSpace ℝ Ys] [CompleteSpace Ys] [Group G₁] [Group G]
  {D : NonlinearData X₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G} {𝒢₁ : ParametrizedGaugeSystem X₁ Y₁ L₁ L₁' G₁} {t₁ : ℝ}
  {𝒢 : ParametrizedGaugeSystem (X₁ × Xb × Xs) ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) (L₁ × Lb) (L₁' × Lb') G} {t : ℝ}

theorem fiberAction_eq_comp (h : 𝒢.IsAdmissible) (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t) (g : G) :
    D.fiberAction g = (snd ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs)) ∘L
      ((𝒢.configurationAction g : (X₁ × Xb × Xs) →L[ℝ] (X₁ × Xb × Xs)) ∘L (inr ℝ X₁ (Xb × Xs) ∘L inr ℝ Xb Xs)) := by
  ext x
  have := congrArg (fun w : X₁ × Xb × Xs => w.2.2) (h.act_sub_act t g (0, 0, x) 0)
  simp only [hD.action_eq, Prod.snd_sub, map_zero, sub_zero] at this
  simpa using this

theorem fiberEquationAction_eq_comp (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t) (g : G) :
    D.fiberEquationAction g = (snd ℝ Yb Ys ∘L snd ℝ Y₁ (Yb × Ys) ∘L fst ℝ (Y₁ × Yb × Ys) (RealCoordinateSpace 1)) ∘L
      ((𝒢.equationAction g : ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) →L[ℝ] ((Y₁ × Yb × Ys) × RealCoordinateSpace 1)) ∘L
        (inl ℝ (Y₁ × Yb × Ys) (RealCoordinateSpace 1) ∘L inr ℝ Y₁ (Yb × Ys) ∘L inr ℝ Yb Ys)) := by
  ext y
  simp [hD.equationAction_eq]

theorem contDiff_fiberAction_and_isFiniteRankLimit [Fact OrbitDirectionsEquivariant] [Fact ApproximableIsClosedIdeal] (h : 𝒢.IsAdmissible) (ha : 𝒢.AdmitsCutoffPerturbation) (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t) :
    (ContDiff ℝ ∞ fun η => D.fiberAction (𝒢.expMap η)) ∧ (ContDiff ℝ ∞ fun η => D.fiberEquationAction (𝒢.expMap η)) ∧
    (∀ η y, IsFiniteRankLimit (fderiv ℝ (fun η' => D.fiberEquationAction (𝒢.expMap η') y) η)) := by
  have hOT := (Fact.out : OrbitDirectionsEquivariant) (X₁ × Xb × Xs) _ _ _ G 𝒢 h
  refine ⟨?_, ?_, ?_⟩
  · rw [show (fun η => D.fiberAction (𝒢.expMap η)) = fun η => (snd ℝ Xb Xs ∘L snd ℝ X₁ (Xb × Xs)) ∘L
      ((𝒢.configurationAction (𝒢.expMap η) : (X₁ × Xb × Xs) →L[ℝ] (X₁ × Xb × Xs)) ∘L (inr ℝ X₁ (Xb × Xs) ∘L inr ℝ Xb Xs))
      from funext fun η => fiberAction_eq_comp h hD _]
    exact contDiff_const.clm_comp (hOT.2.1.clm_comp contDiff_const)
  · rw [show (fun η => D.fiberEquationAction (𝒢.expMap η)) = fun η =>
      (snd ℝ Yb Ys ∘L snd ℝ Y₁ (Yb × Ys) ∘L fst ℝ (Y₁ × Yb × Ys) (RealCoordinateSpace 1)) ∘L
      ((𝒢.equationAction (𝒢.expMap η) : ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) →L[ℝ] ((Y₁ × Yb × Ys) × RealCoordinateSpace 1)) ∘L
        (inl ℝ (Y₁ × Yb × Ys) (RealCoordinateSpace 1) ∘L inr ℝ Y₁ (Yb × Ys) ∘L inr ℝ Yb Ys))
      from funext fun η => fiberEquationAction_eq_comp hD _]
    exact contDiff_const.clm_comp (h.contDiff_equationAction_exp.clm_comp contDiff_const)
  · intro η y
    set P := (snd ℝ Yb Ys ∘L snd ℝ Y₁ (Yb × Ys) ∘L fst ℝ (Y₁ × Yb × Ys) (RealCoordinateSpace 1)) with hP
    set y₀ : (Y₁ × Yb × Ys) × RealCoordinateSpace 1 := ((0, 0, y), 0) with hy₀
    have e : (fun η' => D.fiberEquationAction (𝒢.expMap η') y) = fun η' => P (𝒢.equationAction (𝒢.expMap η') y₀) := by
      funext η'; simp [hP, hy₀, hD.equationAction_eq]
    have hf : DifferentiableAt ℝ (fun η' => 𝒢.equationAction (𝒢.expMap η') y₀) η := by
      have : ContDiff ℝ ∞ (fun η' => (𝒢.equationAction (𝒢.expMap η') :
          ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) →L[ℝ] ((Y₁ × Yb × Ys) × RealCoordinateSpace 1)) y₀) :=
        h.contDiff_equationAction_exp.clm_apply contDiff_const
      exact (this.differentiable (by simp)) η
    have hd : fderiv ℝ (fun η' => D.fiberEquationAction (𝒢.expMap η') y) η = P ∘L fderiv ℝ (fun η' => 𝒢.equationAction (𝒢.expMap η') y₀) η := by
      rw [e]; exact (P.hasFDerivAt.comp η hf.hasFDerivAt).fderiv
    rw [hd]
    exact ((Fact.out : ApproximableIsClosedIdeal) (L₁ × Lb) ((Y₁ × Yb × Ys) × RealCoordinateSpace 1) Ys).2.2.2.2.1 _ P (ha.isFiniteRankLimit_fderiv_equationAction η y₀)

theorem mem_domain_of_fiber_ne_zero (h₁ : 𝒢₁.IsAdmissible) (h : 𝒢.IsAdmissible) (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t) (z : X₁ × Xb × Xs)
    (hz1 : z.1 ∈ D.zeroNeighborhood) (hΩ : (t₁, z.1) ∈ 𝒢₁.domain) (hx : z.2.2 ≠ 0) : (t, z) ∈ 𝒢.domain := by
  have lin := hD.linearData_spec
  have hJ : ∀ x, D.complexStructure (D.complexStructure x) = -x := fun x => by
    have := congrArg (fun A : Xs →L[ℝ] Xs => A x) lin.complexStructure_sq_eq_neg_one.1; exact this
  have Jne : D.complexStructure z.2.2 ≠ 0 := fun h0 => hx (by
    have := hJ z.2.2; rw [h0, map_zero] at this; exact neg_eq_zero.mp this.symm)
  have ipxJx : D.spinorInner z.2.2 (D.complexStructure z.2.2) = 0 := by
    have h1 := lin.spinorInner_complexStructure z.2.2 (D.complexStructure z.2.2)
    rw [hJ, map_neg, lin.spinorInner_symm (D.complexStructure z.2.2) z.2.2] at h1
    linarith
  have pos0 : ∀ v, 0 ≤ D.spinorInner v v := fun v => by
    by_cases hv : v = 0
    · simp [hv]
    · exact (lin.inner_pos_of_ne_zero.1 v hv).le
  have pos1 : ∀ v, 0 ≤ D.factorInner v v := fun v => by
    by_cases hv : v = 0
    · simp [hv]
    · exact (lin.inner_pos_of_ne_zero.2.1 v hv).le
  have posb : ∀ v, 0 ≤ D.circleInner v v := fun v => by
    by_cases hv : v = 0
    · simp [hv]
    · exact (lin.inner_pos_of_ne_zero.2.2 v hv).le
  have z0 : ∀ v, D.spinorInner v v = 0 → v = 0 := fun v hv => by
    by_contra hne; exact (lin.inner_pos_of_ne_zero.1 v hne).ne' hv
  have z1 : ∀ v, D.factorInner v v = 0 → v = 0 := fun v hv => by
    by_contra hne; exact (lin.inner_pos_of_ne_zero.2.1 v hne).ne' hv
  have zb : ∀ v, D.circleInner v v = 0 → v = 0 := fun v hv => by
    by_contra hne; exact (lin.inner_pos_of_ne_zero.2.2 v hne).ne' hv
  apply hD.mem_domain_of_injective_of_stabilizer z hz1
  · rw [injective_iff_map_eq_zero]
    rintro ⟨ξ, f⟩ hv
    obtain ⟨c1, c2⟩ := infinitesimalAction_prod h₁ h hD z ξ f
    set w := 𝒢.infinitesimalAction t z (ξ, f) with hw
    have hv' : 𝒢.gaugeFixing t z w = 0 := hv
    rw [hD.gaugeFixing_eq] at hv'
    have a1 : 𝒢₁.gaugeFixing t₁ z.1 w.1 + D.spinorPairingGauge z.2.2 w.2.2 = 0 := congrArg Prod.fst hv'
    have a2 : D.codifferential w.2.1 + D.spinorPairingForm z.2.2 w.2.2 = 0 := congrArg Prod.snd hv'
    have key : D.factorInner w.1 w.1 + D.circleInner w.2.1 w.2.1 + D.spinorInner w.2.2 w.2.2 = 0 := by
      have e1 := congrArg (fun u => D.factorPairing u ξ) a1
      have e2 := congrArg (fun u => D.circlePairing u f) a2
      simp only [map_add, add_apply, map_zero, zero_apply] at e1 e2
      have q1 := hD.gaugeFixing_adjoint z.1 w.1 ξ
      have q2 := lin.pairing_codifferential_eq_inner w.2.1 f
      have q3 := hD.fiber_gaugeFixing_adjoint z w.2.2 ξ f
      rw [c1] at q1 e1; rw [c2] at q2 e2
      rw [c1]; rw [c2]
      rw [← hw] at q3
      linarith
    have k1 : D.factorInner w.1 w.1 = 0 := by linarith [pos1 w.1, posb w.2.1, pos0 w.2.2]
    have k2 : D.circleInner w.2.1 w.2.1 = 0 := by linarith [pos1 w.1, posb w.2.1, pos0 w.2.2]
    have k3 : D.spinorInner w.2.2 w.2.2 = 0 := by linarith [pos1 w.1, posb w.2.1, pos0 w.2.2]
    have hd1 : 𝒢₁.infinitesimalAction t₁ z.1 ξ = 0 := c1 ▸ z1 _ k1
    have hd0 : D.functionDifferential f = 0 := c2 ▸ zb _ k2
    have hρ : w.2.2 = 0 := z0 _ k3
    have hξ : ξ = 0 := by
      obtain ⟨e, he⟩ := h₁.isInvertible_gaugeFixing_comp_infinitesimalAction t₁ z.1 hΩ
      apply e.injective
      rw [map_zero]
      have : (𝒢₁.gaugeFixing t₁ z.1 ∘L 𝒢₁.infinitesimalAction t₁ z.1) ξ = 0 := by simp [hd1]
      rw [← he] at this; exact this
    obtain ⟨c, hc⟩ := lin.ker_functionDifferential_eq_span_constOne.2 f hd0
    have hρ' : w.2.2 = c • D.complexStructure z.2.2 := by
      rw [hw, hξ, hc, ← hD.infinitesimalAction_one_eq_complexStructure z]
      have : ((0 : L₁), c • D.constOne) = c • ((0 : L₁), D.constOne) := by simp
      rw [this, map_smul]; rfl
    rw [hρ] at hρ'
    have hc0 : c = 0 := by
      rcases smul_eq_zero.mp hρ'.symm with h0 | h0
      · exact h0
      · exact absurd h0 Jne
    rw [hξ, hc, hc0, zero_smul]; rfl
  · intro g hg z'
    rw [hD.action_eq] at hg
    have hq : 𝒢₁.action t₁ (D.groupProjection g) z.1 = z.1 := congrArg Prod.fst hg
    have hβ : D.baseTranslation g = 0 := by
      have := congrArg (fun w : X₁ × Xb × Xs => w.2.1) hg; simpa using this
    have hS : D.fiberAction g z.2.2 = z.2.2 := congrArg (fun w : X₁ × Xb × Xs => w.2.2) hg
    have triv := h₁.actsTrivially_of_act_eq_self t₁ z.1 (D.groupProjection g) hΩ hq
    obtain ⟨a, b, hab, -⟩ := hD.fiberAction_scalar_of_trivial g (fun y => triv.1 t₁ y) hβ
    rw [hab] at hS
    simp only [add_apply, smul_apply, one_apply_eq_self] at hS
    have hp := lin.inner_pos_of_ne_zero.1 z.2.2 hx
    have h1 := congrArg (fun v => D.spinorInner z.2.2 v) hS
    simp only [map_add, map_smul, smul_eq_mul, ipxJx, mul_zero, add_zero] at h1
    have ha : a = 1 := by
      have : (a - 1) * D.spinorInner z.2.2 z.2.2 = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · linarith
    rw [ha, one_smul] at hS
    have hb : b = 0 := by
      have : b • D.complexStructure z.2.2 = 0 := by
        have := congrArg (fun v => v - z.2.2) hS; simpa using this
      rcases smul_eq_zero.mp this with h0 | h0
      · exact h0
      · exact absurd h0 Jne
    rw [hD.action_eq]
    have : D.fiberAction g = 1 := by rw [hab, ha, hb]; simp
    simp [triv.1 t₁, hβ, this]
end ProductDecompositionProperties
end MonopoleEquations
