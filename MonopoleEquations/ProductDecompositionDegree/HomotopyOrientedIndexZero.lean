import MonopoleEquations.ProductDecompositionDegree.HomotopyPerturbationFiniteRank
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace HomotopySystemPerturbation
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
  {σ : X₁ → Y₁} {O : Set X₁} {U : Set (ℝ × X₁)} {l : ℝ → X₁ × Xb → Xs →L[ℝ] Ys}

variable {R₁ : ℝ → X₁ →L[ℝ] (Y₁ × L₁') × RealCoordinateSpace 0}
  {R : ℝ → (X₁ × Xb × Xs) →L[ℝ] (((Y₁ × Yb × Ys) × RealCoordinateSpace 1) × (L₁' × Lb')) × RealCoordinateSpace 0}

theorem unitVector_ne_zero : (unitVector : RealCoordinateSpace 1) ≠ 0 := by
  intro h; have := congrArg (fun v : RealCoordinateSpace 1 => v 0) h; simp [unitVector] at this

theorem homotopySystem_equation_eq_zero_iff (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t) {s : ℝ} {z : X₁ × Xb × Xs} (hy : z.1 ∈ D.zeroNeighborhood)
    (hc : D.spinorInner z.2.2 z.2.2 < D.profileBound) : (D.homotopySystem 𝒢 t σ U l).fieldEquation s z = 0 ↔
    𝒢₁.fieldEquation t₁ z.1 + s • σ z.1 = 0 ∧ D.circleSelfDualDiff z.2.1 = 0 ∧
      D.fiberOperator (z.1, z.2.1) z.2.2 + l s (z.1, z.2.1) z.2.2 = 0 ∧ D.radialProfile (D.spinorInner z.2.2 z.2.2) = 0 := by
  show 𝒢.fieldEquation t z + perturbationTerm σ l s z = 0 ↔ _
  rw [hD.fieldEquation_eq z hy hc]
  simp [perturbationTerm, Prod.ext_iff, unitVector_ne_zero, and_assoc]

theorem mem_homotopySystem_zeroSet_iff (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t) (hF : D.IsAdmissiblePerturbation 𝒢₁ t₁ σ O) (hOp : D.IsEquivariantOperatorFamily 𝒢₁ t₁ σ O U l) (s : ℝ)
    (z : X₁ × Xb × Xs) : (s, z) ∈ (D.homotopySystem 𝒢 t σ U l).zeroSet ↔ (s, z.1) ∈ (𝒢₁.linearPerturbationAt t₁ σ O).zeroSet ∧
      D.circleSelfDualDiff z.2.1 = 0 ∧ (D.fiberOperator (z.1, z.2.1) + l s (z.1, z.2.1)) z.2.2 = 0 ∧ D.spinorInner z.2.2 z.2.2 = D.profileZero := by
  rw [ContinuousLinearMap.add_apply]
  constructor
  · rintro ⟨hΩ, hF0⟩
    have yO := mem_of_mem_operatorDomain hOp hΩ.1
    rw [homotopySystem_equation_eq_zero_iff hD (hF.subset_domain _ yO).2 hΩ.2.2] at hF0
    exact ⟨⟨⟨trivial, yO⟩, hF0.1⟩, hF0.2.1, hF0.2.2.1, hD.radialProfile_nondegenerate_zero.2.2.2.2.2 _ hΩ.2.2 hF0.2.2.2⟩
  · rintro ⟨hZ1, hb, hx, hc⟩
    have hU := hOp.zeroSet_subset hZ1
    have yO : z.1 ∈ O := hZ1.1.2
    have hcc : D.spinorInner z.2.2 z.2.2 < D.profileBound := hc ▸ hD.radialProfile_nondegenerate_zero.2.2.1
    refine ⟨⟨hU, (ne_zero_iff_spinorInner_pos hD _).2 (hc ▸ hD.radialProfile_nondegenerate_zero.2.1), hcc⟩, ?_⟩
    exact (homotopySystem_equation_eq_zero_iff hD (hF.subset_domain _ yO).2 hcc).2 ⟨hZ1.2, hb, hx, by rw [hc]; exact hD.radialProfile_nondegenerate_zero.2.2.2.1⟩

theorem homotopySystem_isOrientedIndexZero [Fact OperationsPreserveAdmissibility] [Fact ProductStructureProperties] [Fact ApproximableIsClosedIdeal] (hG₁ : 𝒢₁.IsOrientedIndexZero R₁) (hG : 𝒢.IsOrientedIndexZero R)
    (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t) (hF : D.IsAdmissiblePerturbation 𝒢₁ t₁ σ O) (hOp : D.IsEquivariantOperatorFamily 𝒢₁ t₁ σ O U l) :
    (D.homotopySystem 𝒢 t σ U l).IsOrientedIndexZero (fun _ => R t) := by
  have hS := (Fact.out : OperationsPreserveAdmissibility) _ _ _ _ G 𝒢 hG.isAdmissible
  have hR := hS.2.2.2.1 (fun _ => t) contDiff_const
  have hS2 := (Fact.out : OperationsPreserveAdmissibility) _ _ _ _ G (𝒢.reparametrize fun _ => t) hR.1
  have hP : (𝒢.reparametrize fun _ => t).IsEquivariantPerturbation (D.homotopySystem 𝒢 t σ U l).domain (perturbationTerm σ l) :=
    ⟨contDiffOn_perturbationTerm hF hOp, fun _ _ g h => perturbationTerm_action_eq_equationAction hD hF hOp g h, fun _ _ h => isFiniteRankLimit_fderiv_perturbationTerm hF hOp h⟩
  have hW := hS2.2.2.1 (D.homotopySystem 𝒢 t σ U l).domain (perturbationTerm σ l) ⟨isOpen_homotopySystem_domain hOp, fun _ _ g h => action_mem_homotopySystem_domain hD hOp g h⟩
    (fun p hp => mem_domain_of_mem_homotopySystem_domain (s := p.1) (z := p.2) hG₁ hG hD hF hOp hp) hP
  rw [homotopySystem_eq_retime_add_perturbationTerm]
  exact ⟨hW.1, hW.2.1 (hR.2.1 hG.cutoffPerturbable), hW.2.2 0 _ (hR.2.2.1 0 R hG.invariantOrientation)⟩

theorem exists_spinor_ne_zero (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t) (w : X₁ × Xb) : ∃ x : Xs, x ≠ 0 := by
  by_contra hno
  push_neg at hno
  have : Subsingleton Xs := ⟨fun a b => by rw [hno a, hno b]⟩
  have h2 := (hD.isFiniteIndex_fiberOperator w).2.1
  have h0 : Module.finrank ℝ (D.fiberOperator w).ker = 0 := Module.finrank_zero_of_subsingleton
  simp only [index, h0] at h2
  omega

theorem match_homotopySystem_zero [Fact ProductStructureProperties] (hG₁ : 𝒢₁.IsOrientedIndexZero R₁) (hG : 𝒢.IsOrientedIndexZero R)
    (hD : D.IsProductDecomposition 𝒢₁ t₁ 𝒢 t) (hF : D.IsAdmissiblePerturbation 𝒢₁ t₁ σ O) (hOp : D.IsEquivariantOperatorFamily 𝒢₁ t₁ σ O U l) (hO : O.Nonempty)
    (hl0 : ∀ w, ((0 : ℝ), w.1) ∈ U → l 0 w = 0) :
    𝒢.HasSameGermAlongZeros R t (D.homotopySystem 𝒢 t σ U l) (fun _ => R t) 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun g => ⟨fun h => ?_, fun h => ?_⟩, rfl, ?_⟩
  · exact ⟨fun _ x => h.1 t x, h.2⟩
  · obtain ⟨y, hy⟩ := hO
    obtain ⟨x, hx⟩ := exists_spinor_ne_zero hD (y, 0)
    have hy' := hF.subset_domain y hy
    have hm : (t, ((y, 0, x) : X₁ × Xb × Xs)) ∈ 𝒢.domain :=
      ((Fact.out : ProductStructureProperties) X₁ Y₁ L₁ L₁' Xb Yb Lb Lb' Xs Ys G₁ G D 𝒢₁ t₁ 𝒢 t R₁ R hG₁ hG hD).2.1
        (y, 0, x) hy'.2 hy'.1 hx
    exact hG.isAdmissible.actsTrivially_of_act_eq_self t _ g hm (h.1 0 _)
  · refine ⟨{x | ((0 : ℝ), x) ∈ (D.homotopySystem 𝒢 t σ U l).domain}, (isOpen_homotopySystem_domain hOp).preimage (by fun_prop),
      fun x g hx => action_mem_homotopySystem_domain hD hOp g hx, fun x hx => ⟨mem_domain_of_mem_homotopySystem_domain hG₁ hG hD hF hOp hx, hx, ?_, rfl⟩, ?_,
      fun x hx => hx.1⟩
    · show 𝒢.fieldEquation t x = 𝒢.fieldEquation t x + perturbationTerm σ l 0 x
      have : perturbationTerm (Yb := Yb) σ l 0 x = 0 := by simp [perturbationTerm, hl0 (x.1, x.2.1) hx.1]
      rw [this, add_zero]
    · intro z hz
      obtain ⟨hO1, hΩ1, hc⟩ := hD.zeroSet_mem_zeroNeighborhood_domain_bounded z hz
      have hFz : 𝒢.fieldEquation t z = 0 := hz.2
      rw [hD.fieldEquation_eq z hO1 hc] at hFz
      have hF1 : 𝒢₁.fieldEquation t₁ z.1 = 0 := congrArg (fun p => p.1.1) hFz
      have hψ : D.radialProfile (D.spinorInner z.2.2 z.2.2) = 0 := by
        have := congrArg (fun p => p.2) hFz
        simpa [unitVector_ne_zero] using this
      have hZ1 : ((0 : ℝ), z.1) ∈ (𝒢₁.linearPerturbationAt t₁ σ O).zeroSet :=
        ⟨⟨trivial, hF.zeroSet_subset z.1 ⟨hΩ1, hF1⟩⟩, by show 𝒢₁.fieldEquation t₁ z.1 + (0 : ℝ) • σ z.1 = 0; simp [hF1]⟩
      have hc2 := hD.radialProfile_nondegenerate_zero.2.2.2.2.2 _ hc hψ
      exact ⟨hOp.zeroSet_subset hZ1, (ne_zero_iff_spinorInner_pos hD _).2 (hc2 ▸ hD.radialProfile_nondegenerate_zero.2.1), hc⟩

end HomotopySystemPerturbation

theorem homotopyOrientedIndexZero_holds [Fact ApproximableIsClosedIdeal] [Fact OperationsPreserveAdmissibility] [Fact ProductStructureProperties] : HomotopySystemOriented := by
  intro X₁ _ _ _ Y₁ _ _ _ L₁ _ _ _ L₁' _ _ _ Xb _ _ _ Yb _ _ _ Lb _ _ _ Lb' _ _ _ Xs _ _ _ Ys _ _ _
    G₁ G _ _ D 𝒢₁ t₁ 𝒢 t R₁ R hG₁ hG hD σ O U l hF hOp
  exact ⟨HomotopySystemPerturbation.homotopySystem_isOrientedIndexZero hG₁ hG hD hF hOp, fun hO hl0 => HomotopySystemPerturbation.match_homotopySystem_zero hG₁ hG hD hF hOp hO hl0,
    fun s z => HomotopySystemPerturbation.mem_homotopySystem_zeroSet_iff hD hF hOp s z⟩

instance instFactHomotopySystemOriented [Fact ApproximableIsClosedIdeal] [Fact OperationsPreserveAdmissibility] [Fact ProductStructureProperties] :
    Fact HomotopySystemOriented := ⟨homotopyOrientedIndexZero_holds⟩

end MonopoleEquations
