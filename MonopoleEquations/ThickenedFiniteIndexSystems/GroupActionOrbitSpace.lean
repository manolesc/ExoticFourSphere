import MonopoleEquations.ThickenedFiniteIndexSystems.FibreDerivative
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChartTransitionSmoothness

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L]
  [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']
  [Group G] {𝒢 : ParametrizedGaugeSystem X Y L L' G}

theorem action_inv_action (hV : 𝒢.IsAdmissible) (t : ℝ) (g : G) (x : X) : 𝒢.action t g⁻¹ (𝒢.action t g x) = x := by
  rw [← hV.act_mul, inv_mul_cancel, hV.act_one]

theorem action_eq_action_zero_add (hV : 𝒢.IsAdmissible) (t : ℝ) (g : G) (x : X) :
    𝒢.action t g x = 𝒢.action t g 0 + 𝒢.configurationAction g x := by
  have h := hV.act_sub_act t g x 0
  rw [sub_zero] at h
  rw [← h]
  abel

theorem hasFDerivAt_action (hV : 𝒢.IsAdmissible) (t : ℝ) (g : G) (x : X) :
    HasFDerivAt (fun y => 𝒢.action t g y) (𝒢.configurationAction g : X →L[ℝ] X) x := by
  have h : (fun y => 𝒢.action t g y) = fun y => 𝒢.action t g 0 + (𝒢.configurationAction g : X →L[ℝ] X) y :=
    funext fun y => by rw [action_eq_action_zero_add hV t g y]; rfl
  rw [h]
  exact (ContinuousLinearMap.hasFDerivAt _).const_add _

theorem infinitesimalAction_fderiv_add_fderiv_eq (hV : 𝒢.IsAdmissible) (t : ℝ) (x' : X) (α : X → L) (β : X → X)
    (hα : DifferentiableAt ℝ α x') (hβ : DifferentiableAt ℝ β x') (hα0 : α x' = 0)
    (hβ0 : β x' = x') (h : ∀ᶠ y in 𝓝 x', 𝒢.action t (𝒢.expMap (α y)) (β y) = y) (b : X) :
    𝒢.infinitesimalAction t x' (fderiv ℝ α x' b) + fderiv ℝ β x' b = b := by
  let Φ : L × X → X := fun p => 𝒢.action t (𝒢.expMap p.1) p.2
  have hΦ : Differentiable ℝ Φ := by
    have h1 : ContDiff ℝ ∞ (fun p : L × X => ((p.1, t, p.2) : L × ℝ × X)) := by fun_prop
    exact (hV.contDiff_act_exp.comp h1).differentiable (by simp)
  have hcomp : fderiv ℝ (fun y => Φ (α y, β y)) x' = ContinuousLinearMap.id ℝ X := by
    have h' : (fun y => Φ (α y, β y)) =ᶠ[𝓝 x'] (fun y => y) := h
    rw [h'.fderiv_eq]
    exact fderiv_fun_id
  have hchain : fderiv ℝ (fun y => Φ (α y, β y)) x' =
      fderiv ℝ Φ (α x', β x') ∘L (fderiv ℝ α x').prod (fderiv ℝ β x') := by
    have hh : HasFDerivAt (fun y => Φ (α y, β y))
        (fderiv ℝ Φ (α x', β x') ∘L (fderiv ℝ α x').prod (fderiv ℝ β x')) x' :=
      HasFDerivAt.comp (g := Φ) x' (hΦ _).hasFDerivAt (hα.hasFDerivAt.prodMk hβ.hasFDerivAt)
    exact hh.fderiv
  have key := congrArg (fun T : X →L[ℝ] X => T b) (hchain.symm.trans hcomp)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply] at key
  rw [hα0, hβ0] at key
  have hsplit : ((fderiv ℝ α x' b, fderiv ℝ β x' b) : L × X) =
      ContinuousLinearMap.inl ℝ L X (fderiv ℝ α x' b) +
        ContinuousLinearMap.inr ℝ L X (fderiv ℝ β x' b) := by simp
  rw [hsplit, map_add] at key
  have hl : fderiv ℝ Φ (0, x') ∘L ContinuousLinearMap.inl ℝ L X = 𝒢.infinitesimalAction t x' :=
    (fderiv_apply_prodMk_left Φ (0, x') (hΦ _)).symm
  have hid : fderiv ℝ (fun x => Φ (0, x)) x' = ContinuousLinearMap.id ℝ X := by
    have : (fun x => Φ (0, x)) = fun x => x := by
      funext x
      simp [Φ, hV.exp_zero, hV.act_one]
    rw [this]
    exact fderiv_fun_id
  have hr : fderiv ℝ Φ (0, x') ∘L ContinuousLinearMap.inr ℝ L X = ContinuousLinearMap.id ℝ X :=
    (fderiv_apply_prodMk_right Φ (0, x') (hΦ _)).symm.trans hid
  have e1 : fderiv ℝ Φ (0, x') (ContinuousLinearMap.inl ℝ L X (fderiv ℝ α x' b)) =
      𝒢.infinitesimalAction t x' (fderiv ℝ α x' b) := by rw [← hl]; rfl
  have e2 : fderiv ℝ Φ (0, x') (ContinuousLinearMap.inr ℝ L X (fderiv ℝ β x' b)) =
      fderiv ℝ β x' b := by
    have := congrArg (fun T : X →L[ℝ] X => T (fderiv ℝ β x' b)) hr
    simpa using this
  rw [e1, e2] at key
  exact key

theorem toOrbitSpace_eq_iff (hQ : OrbitMapOpenSeparated) (hV : 𝒢.IsAdmissible) (z z' : ℝ × X) :
    𝒢.toOrbitSpace z = 𝒢.toOrbitSpace z' ↔ z'.1 = z.1 ∧ ∃ g, z'.2 = 𝒢.action z.1 g z.2 :=
  (hQ X Y L L' G 𝒢 hV).2.2.1 z z'

theorem continuous_toOrbitSpace (hQ : OrbitMapOpenSeparated) (hV : 𝒢.IsAdmissible) : Continuous 𝒢.toOrbitSpace :=
  (hQ X Y L L' G 𝒢 hV).2.1

variable {r : ℕ} {V V' : Set (ℝ × RealCoordinateSpace r)} {ψ ψ' : ℝ × RealCoordinateSpace r → X}

theorem continuousOn_toOrbitSpace_chart (hQ : OrbitMapOpenSeparated) (hV : 𝒢.IsAdmissible) (hc : 𝒢.IsLiftedChart V ψ) :
    ContinuousOn (fun v => 𝒢.toOrbitSpace (v.1, ψ v)) V :=
  (continuous_toOrbitSpace hQ hV).comp_continuousOn (continuousOn_fst.prodMk hc.contDiffOn.continuousOn)

theorem isOpen_chart_overlap (hQ : OrbitMapOpenSeparated) (hV : 𝒢.IsAdmissible) (hc : 𝒢.IsLiftedChart V ψ) (hc' : 𝒢.IsLiftedChart V' ψ') :
    IsOpen {v ∈ V | ∃ v' ∈ V', 𝒢.toOrbitSpace (v'.1, ψ' v') = 𝒢.toOrbitSpace (v.1, ψ v)} := by
  obtain ⟨O', hO', hO'eq⟩ := hc'.exists_isOpen_image_eq_inter V' subset_rfl hc'.isOpen
  have hset : {v ∈ V | ∃ v' ∈ V', 𝒢.toOrbitSpace (v'.1, ψ' v') = 𝒢.toOrbitSpace (v.1, ψ v)} =
      V ∩ (fun v => 𝒢.toOrbitSpace (v.1, ψ v)) ⁻¹' O' := by
    ext v
    constructor
    · rintro ⟨hv, v', hv', he⟩
      refine ⟨hv, ?_⟩
      have : 𝒢.toOrbitSpace (v.1, ψ v) ∈ (fun v => 𝒢.toOrbitSpace (v.1, ψ' v)) '' V' := ⟨v', hv', he⟩
      rw [hO'eq] at this
      exact this.1
    · rintro ⟨hv, hO⟩
      have hZ : 𝒢.toOrbitSpace (v.1, ψ v) ∈ 𝒢.orbitZeroSet := ⟨_, hc.mem_zeroSet v hv, rfl⟩
      have : 𝒢.toOrbitSpace (v.1, ψ v) ∈ (fun v => 𝒢.toOrbitSpace (v.1, ψ' v)) '' V' := by
        rw [hO'eq]; exact ⟨hO, hZ⟩
      obtain ⟨v', hv', he⟩ := this
      exact ⟨hv, v', hv', he⟩
  rw [hset]
  exact (continuousOn_toOrbitSpace_chart hQ hV hc).isOpen_inter_preimage hc.isOpen hO'

theorem tendsto_chartTransition (hQ : OrbitMapOpenSeparated) (hV : 𝒢.IsAdmissible) (hc : 𝒢.IsLiftedChart V ψ) (hc' : 𝒢.IsLiftedChart V' ψ')
    (τ : ℝ × RealCoordinateSpace r → ℝ × RealCoordinateSpace r)
    (hτ : ∀ v ∈ V, (∃ v' ∈ V', 𝒢.toOrbitSpace (v'.1, ψ' v') = 𝒢.toOrbitSpace (v.1, ψ v)) →
      τ v ∈ V' ∧ 𝒢.toOrbitSpace ((τ v).1, ψ' (τ v)) = 𝒢.toOrbitSpace (v.1, ψ v))
    (v : ℝ × RealCoordinateSpace r) (hv : v ∈ V) (hW : ∃ v' ∈ V', 𝒢.toOrbitSpace (v'.1, ψ' v') = 𝒢.toOrbitSpace (v.1, ψ v)) :
    Tendsto τ (𝓝 v) (𝓝 (τ v)) := by
  rw [tendsto_nhds]
  intro U hU hτU
  obtain ⟨hτV, hτe⟩ := hτ v hv hW
  obtain ⟨O'', hO'', hO''eq⟩ := hc'.exists_isOpen_image_eq_inter (U ∩ V') inter_subset_right (hU.inter hc'.isOpen)
  have hvO : 𝒢.toOrbitSpace (v.1, ψ v) ∈ O'' := by
    have : 𝒢.toOrbitSpace ((τ v).1, ψ' (τ v)) ∈ (fun v => 𝒢.toOrbitSpace (v.1, ψ' v)) '' (U ∩ V') :=
      ⟨τ v, ⟨hτU, hτV⟩, rfl⟩
    rw [hO''eq, hτe] at this
    exact this.1
  have hN : V ∩ (fun v => 𝒢.toOrbitSpace (v.1, ψ v)) ⁻¹' O'' ∈ 𝓝 v :=
    ((continuousOn_toOrbitSpace_chart hQ hV hc).isOpen_inter_preimage hc.isOpen hO'').mem_nhds ⟨hv, hvO⟩
  refine Filter.mem_of_superset hN ?_
  rintro w ⟨hw, hwO⟩
  have hZ : 𝒢.toOrbitSpace (w.1, ψ w) ∈ 𝒢.orbitZeroSet := ⟨_, hc.mem_zeroSet w hw, rfl⟩
  have : 𝒢.toOrbitSpace (w.1, ψ w) ∈ (fun v => 𝒢.toOrbitSpace (v.1, ψ' v)) '' (U ∩ V') := by
    rw [hO''eq]; exact ⟨hwO, hZ⟩
  obtain ⟨w', ⟨hw'U, hw'V⟩, he⟩ := this
  obtain ⟨hτwV, hτwe⟩ := hτ w hw ⟨w', hw'V, he⟩
  have : τ w = w' := hc'.injOn_toOrbitSpace hτwV hw'V (hτwe.trans he.symm)
  show τ w ∈ U
  rw [this]
  exact hw'U

end ChartTransitionSmoothness
end MonopoleEquations
