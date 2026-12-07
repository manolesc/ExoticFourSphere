import MonopoleEquations.ThinTubeGluing.SolutionCount
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
import MonopoleEquations.ConnectionsAndCurvature.LocalConfigurationsAndPullback
import MonopoleEquations.BubblingCompactness.LocalConfigurationEnergy
import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace LocalSolutionFamilies

theorem exists_forall_le_of_finite {I : Type} [Finite I] (f : I → ℝ) : ∃ M, ∀ i, f i ≤ M := by
  obtain ⟨M, hM⟩ := (Set.finite_range f).bddAbove
  exact ⟨M, fun i => hM ⟨i, rfl⟩⟩

theorem exists_pos_forall_le_of_finite {I : Type} [Finite I] (f : I → ℝ) (hf : ∀ i, 0 < f i) : ∃ m > 0, ∀ i, m ≤ f i := by
  obtain ⟨M, hM⟩ := exists_forall_le_of_finite (fun i => 1 / f i)
  refine ⟨1 / max M 1, by positivity, fun i => ?_⟩
  have hfi := hf i
  have h1 : 1 / f i ≤ max M 1 := (hM i).trans (le_max_left _ _)
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hfi] at h1
  linarith [mul_comm (f i) (max M 1)]

theorem hasWindingClass_mono {w R δ δ' : ℝ} {Φ : ℂ → MatterSpace} (h : HasWindingClass w R δ Φ) (hδ : δ ≤ δ') : HasWindingClass w R δ' Φ := by
  obtain ⟨g, hg, hu, h1, h2⟩ := h
  exact ⟨g, hg, hu, fun θ hθ => (h1 θ hθ).trans_le hδ, h2⟩

theorem hasWindingClass_congr {w R δ : ℝ} {Φ Φ' : ℂ → MatterSpace} (h : HasWindingClass w R δ Φ) (hR : 0 ≤ R)
    (he : ∀ u : ℂ, ‖u‖ = R → Φ u = Φ' u) : HasWindingClass w R δ Φ' := by
  obtain ⟨g, hg, hu, h1, h2⟩ := h
  refine ⟨g, hg, hu, fun θ hθ => ?_, h2⟩
  rw [← he]
  · exact h1 θ hθ
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hR]

theorem modelSolutionList_anti {R₁ R₂ : ℝ} {e : ℂ → BoundedPolynomialMap} {δN δN' δ Rc : ℝ} {I : Type} {y : I → Fin 4 → ℝ}
    {z c' : I → ℂ → FieldSpace} (h : ModelSolutionEnumeration R₁ R₂ e δN δ Rc I y z c') (hδ : δN' ≤ δN) :
    ModelSolutionEnumeration R₁ R₂ e δN' δ Rc I y z c' :=
  ⟨h.isNormalizedModelSolution, h.eq_of_gaugeEquivalent, fun h' z' hs hc => h.exists_equiv_of_solution h' z' hs (hasWindingClass_mono hc hδ), h.odd_card⟩

theorem isGaugeNearModel_mono {J r r' : ℝ} {c : RealFourSpace → FieldSpace} {z : ℂ → FieldSpace} (h : IsGaugeNearModel J r c z) (hr : r ≤ r') :
    IsGaugeNearModel J r' c z := by
  obtain ⟨g, hg, s, hs, h⟩ := h
  exact ⟨g, hg, s, hs.trans_le hr, h⟩

theorem jetNormLeOn_mono {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {K : Set RealFourSpace} {k : ℕ} {θ θ' : ℝ}
    {f : RealFourSpace → W} (h : JetNormLeOn K k θ f) (hθ : θ ≤ θ') : JetNormLeOn K k θ' f :=
  fun x hx j hj => (h x hx j hj).trans hθ

theorem isCloseToModel_mono {k : ℕ} {θ θ' J : ℝ} {N₀ : RealFourSpace → MatterSpace → EquationSpace} {L : DeckLattice} {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace}
    (h : IsCloseToModel k θ J N₀ L e N) (hθ : θ ≤ θ') : IsCloseToModel k θ' J N₀ L e N :=
  ⟨h.mesh_le.trans hθ, fun x hx j hj => (h.norm_iteratedFDeriv_frame_sub_le x hx j hj).trans hθ, fun x hx v j hj => (h.norm_iteratedFDeriv_rhs_sub_le x hx v j hj).trans hθ⟩

theorem norm_zOf (u : ℂ) : ‖threeHalvesPow u‖ = ‖u‖ ^ (3 / 2 : ℝ) := by
  unfold threeHalvesPow
  have : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_cpow_real]

theorem complexCoord_complexEmbedding (u : ℂ) : planeComplexCoord (complexEmbedding u) = u := by
  apply Complex.ext <;> simp [planeComplexCoord, complexEmbedding]

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}

theorem near_mono {S : ConformalStructureData B} {c : Configuration 𝒜 2 2 RepresentationSpace} {O O' : Set X} {δ δ' : ℝ} (h : S.IsNearSeedOrbit c O δ)
    (hO : O' ⊆ O) (hδ : δ ≤ δ') : S.IsNearSeedOrbit c O' δ' :=
  fun a x hx => (h a x ⟨hx.1, hO hx.2⟩).trans_le hδ

theorem isUnitaryGaugeOver_mono {c₀ c : Configuration 𝒜 2 2 RepresentationSpace} {O : Set X} {δ δ' : ℝ} (h : IsUnitaryGaugeOver c₀ c O δ) (hδ : δ ≤ δ') :
    IsUnitaryGaugeOver c₀ c O δ' :=
  fun a x hx => ⟨(h a x hx).1, (h a x hx).2.trans hδ⟩

theorem far_mono {S : ConformalStructureData B} {Ω O : Set X} {lam : X → ℝ} {Xp : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} {θ₀ θ₀' : ℝ}
    (h : S.PairingHypotheses Ω O lam Xp θ₀) (hθ : θ₀ ≤ θ₀') : S.PairingHypotheses Ω O lam Xp θ₀' where
  admissible := h.admissible
  isOpen_and_subset := h.isOpen_and_subset
  contMDiff_and_mem_of_ne_one := h.contMDiff_and_mem_of_ne_one
  admissible_perturbation := h.admissible_perturbation
  cutoff_eq_one_and_one_le := h.cutoff_eq_one_and_one_le
  error_le_mul_weight := fun a x hx => by
    have hl : 0 ≤ 𝒜.localize lam a x := le_trans zero_le_one (h.cutoff_eq_one_and_one_le _ hx.2).2
    exact ⟨(h.error_le_mul_weight a x hx).1.trans (mul_le_mul_of_nonneg_right hθ hl), fun v => ((h.error_le_mul_weight a x hx).2 v).trans hθ⟩

theorem isGluedSolution_mono {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} {T : TubeCoveringChart S.metric Ω L ρ} {n : RepresentationSpace → RankTwoGaugeAlgebra}
    {lam : X → ℝ} {Xp : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} {θ₀ θ₀' R J θ θ' : ℝ} {e : ℂ → BoundedPolynomialMap} {y : Fin 4 → ℝ}
    {zU : ℂ → FieldSpace} {H : RealFourSpace → GaugeAmbientAlgebra 2 2} {c₀ z : Configuration 𝒜 2 2 RepresentationSpace}
    (h : T.IsGluedSolution n lam Xp θ₀ R J θ e y zU H c₀ z) (h0 : θ₀ ≤ θ₀') (h1 : θ ≤ θ') :
    T.IsGluedSolution n lam Xp θ₀' R J θ' e y zU H c₀ z where
  isAdapted := h.isAdapted
  pairingHypotheses := far_mono h.pairingHypotheses h0
  isRealization := h.isRealization
  radius_add_one_lt := h.radius_add_one_lt
  isCloseToModel := isCloseToModel_mono h.isCloseToModel h1
  isPerturbedSolution := h.isPerturbedSolution
  unitaryGauge := isUnitaryGaugeOver_mono h.unitaryGauge h0
  norm_sub_le := fun a x hx => (h.norm_sub_le a x hx).trans h0
  fieldGaugeTransform_eq_pullback := h.fieldGaugeTransform_eq_pullback
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

theorem isEquivariantPointwisePerturbation_const {F : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} (h : IsEquivariantPointwisePerturbation B F) (t₀ : ℝ) : IsEquivariantPointwisePerturbation B (fun _ => F t₀) where
  isSmoothFibreMapFamily := ⟨fun a => (h.isSmoothFibreMapFamily.contDiffOn a).comp (f := fun z : ℝ × RealFourSpace × V => (t₀, z.2))
      ((contDiff_const.prodMk contDiff_snd).contDiffOn) (fun z hz => ⟨mem_univ _, hz.2⟩),
    fun _ a b x hx v => h.isSmoothFibreMapFamily.apply_transition_eq t₀ a b x hx v⟩
  apply_groupAction_eq := fun _ a x hx g hg v => h.apply_groupAction_eq t₀ a x hx g hg v

theorem isEquivariantPointwisePerturbation_zero : IsEquivariantPointwisePerturbation B (fun _ => (0 : 𝒜.LocalFamily (V → EquationFibre r s V))) where
  isSmoothFibreMapFamily := ⟨fun _ => contDiffOn_const, fun _ a b x _ v => by simp⟩
  apply_groupAction_eq := fun _ a x _ g _ v => by simp [FibreAlgebra.actOnEquation]; rfl
end

end LocalSolutionFamilies
end MonopoleEquations
