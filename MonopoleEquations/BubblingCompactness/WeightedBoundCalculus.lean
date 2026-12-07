import MonopoleEquations.BubblingCompactness.DeformationConnectionSplitting
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalCurvatureEstimates

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem adjointMatrix_one (a b : Fin 3) : conjImMatrix 1 a b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [conjImMatrix, imaginaryUnits, imCoords]

theorem selfDualMap_one {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (u : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap 1 κ u a = κ (u a) := by
  simp [selfDualTensorMap, adjointMatrix_one]

theorem adjoint_apply_inl (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) (a : Fin r) (k : Fin 3) :
    InfinitesimalGaugeAlgebra.adjointAction g ξ (.inl (a, k)) = imCoords (g.1 a * (imaginaryQuaternion fun k => ξ (.inl (a, k))) * star (g.1 a)) k := rfl

theorem bracket_def (ξ η : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.bracket ξ η = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * InfinitesimalGaugeAlgebra.toGaugeAlgebra η - InfinitesimalGaugeAlgebra.toGaugeAlgebra η * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) := rfl

theorem mem_unitary_const_quaternion (q : ℍ) (h : star q * q = 1) (h' : q * star q = 1) :
    ((fun _ => q, 1) : GaugeAmbientAlgebra r s) ∈ unitary (GaugeAmbientAlgebra r s) := by
  refine ⟨Prod.ext (funext fun _ => h) ?_, Prod.ext (funext fun _ => h') ?_⟩ <;> simp

theorem bracket_eq_zero_of_forall_adjointAction_eq {η : InfinitesimalGaugeAlgebra r s} (h : ∀ g ∈ unitary (GaugeAmbientAlgebra r s), InfinitesimalGaugeAlgebra.adjointAction g η = η) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.bracket ξ η = 0 := by
  have h0 := h _ (mem_unitary_const_quaternion (quaternionMk 0 1 0 0) (by ext <;> simp) (by ext <;> simp))
  have h1 := h _ (mem_unitary_const_quaternion (quaternionMk 0 0 1 0) (by ext <;> simp) (by ext <;> simp))
  have hz : ∀ a k, η (.inl (a, k)) = 0 := by
    intro a k
    have e0 := congrArg (fun v : InfinitesimalGaugeAlgebra r s => v (.inl (a, k))) h0
    have e1 := congrArg (fun v : InfinitesimalGaugeAlgebra r s => v (.inl (a, k))) h1
    simp only [adjoint_apply_inl] at e0 e1
    fin_cases k <;> simp [imCoords, imaginaryQuaternion] at e0 e1 ⊢ <;> linarith
  have hq : (InfinitesimalGaugeAlgebra.toGaugeAlgebra η).1 = 0 := by
    funext a
    show (imaginaryQuaternion fun k => η (.inl (a, k))) = 0
    ext <;> simp [imaginaryQuaternion, hz]
  have : InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * InfinitesimalGaugeAlgebra.toGaugeAlgebra η - InfinitesimalGaugeAlgebra.toGaugeAlgebra η * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ = 0 := by
    refine Prod.ext ?_ ?_
    · simp [hq]
    · simp [mul_comm]
  rw [bracket_def, this, map_zero]

theorem infinitesimalAction_comm_of_isEquivariantProjection {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {π : V →L[ℝ] V} (h : P.IsEquivariantProjection π) (ξ : InfinitesimalGaugeAlgebra r s)
    (v : V) : P.infinitesimalAction ξ (π v) = π (P.infinitesimalAction ξ v) := by
  have hd : HasFDerivAt P.groupAction (fderiv ℝ P.groupAction 1) 1 :=
    (hP.contDiff_groupAction.differentiable (by simp) 1).hasFDerivAt
  have h1 := (ContinuousLinearMap.apply ℝ V (π v)).hasFDerivAt.comp (1 : GaugeAmbientAlgebra r s) hd
  have h2 := (π ∘L ContinuousLinearMap.apply ℝ V v).hasFDerivAt.comp (1 : GaugeAmbientAlgebra r s) hd
  have he : (ContinuousLinearMap.apply ℝ V (π v)) ∘ P.groupAction =
      (π ∘L ContinuousLinearMap.apply ℝ V v) ∘ P.groupAction := by
    funext g
    exact (congrArg (fun T : V →L[ℝ] V => T v) (h.2.2.2 g)).symm
  rw [he] at h1
  exact congrArg (fun T : GaugeAmbientAlgebra r s →L[ℝ] V => T (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ)) (h1.unique h2)

theorem norm_apply_le_of_isEquivariantProjection {P : QuaternionicRepresentation r s V} {π : V →L[ℝ] V} (h : P.IsEquivariantProjection π) (v : V) : ‖π v‖ ≤ ‖v‖ := by
  have h1 : π (π v) = π v := congrArg (fun T : V →L[ℝ] V => T v) h.1
  have h2 : ‖π v‖ ^ 2 ≤ ‖v‖ * ‖π v‖ := by
    rw [← real_inner_self_eq_norm_sq, h.2.1, h1]
    exact real_inner_le_norm _ _
  rcases (norm_nonneg (π v)).eq_or_lt with h3 | h3
  · rw [← h3]; exact norm_nonneg _
  · nlinarith

theorem scale_eq_sum_smul_scale_single (τ : GaugeFactor r s → ℝ) (ξ : InfinitesimalGaugeAlgebra r s) :
    InfinitesimalGaugeAlgebra.couplingScale τ ξ = ∑ f, τ f • InfinitesimalGaugeAlgebra.couplingScale (Pi.single f 1) ξ := by
  ext α
  have : ∀ (t : GaugeFactor r s → ℝ), InfinitesimalGaugeAlgebra.couplingScale t ξ α = t α.factor * ξ α := fun _ => rfl
  simp [this, Pi.single_apply, -Fintype.sum_sum_type]

section
variable {ι W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {F : FramedScaleFamily ι} {Γ : ι → Connection W}

theorem hasWeight_bounded_const [Fact HasWeightMonotoneAndBoundedSections] (h1 : ∀ n d x t, F.jetBound n d x t → 1 ≤ t) (hF : UniformlyBoundedFrames ⊤ F.domain F.frame)
    {c : ι → ℝ} {C : ℝ} (hc : ∀ n, |c n| ≤ C) :
    F.HasWeight (fun _ => (0 : Connection ℝ)) (fun n _ => c n) 0 0 := by
  refine ((Fact.out : HasWeightMonotoneAndBoundedSections) ι ℝ F (fun _ => (0 : Connection ℝ)) h1).2 hF |>.2.2 _ (fun k => ?_)
    (fun _ => contDiffOn_const) ⟨⊤, fun _ _ => trivial, fun _ _ _ _ _ => rfl⟩
  refine ⟨C, eventually_top.2 fun n => ⟨(F.frame_isSmoothOn n).isOpen, contDiffOn_const, fun j _ y _ => ?_⟩⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using hc n
  · rw [iteratedFDeriv_const_of_ne hj.ne']
    simpa using (abs_nonneg _).trans (hc n)

theorem hasWeight_bounded_smul [Fact HasWeightMonotoneAndBoundedSections] [Fact HasWeightLinearityRules] [Fact HasWeightBilinearRule] (h1 : ∀ n d x t, F.jetBound n d x t → 1 ≤ t)
    (hF : UniformlyBoundedFrames ⊤ F.domain F.frame) {c : ι → ℝ} {C : ℝ} (hc : ∀ n, |c n| ≤ C) {u : ι → RealFourSpace → W} {w d : ℕ}
    (hu : F.HasWeight Γ u w d) : F.HasWeight Γ (fun n x => c n • u n x) w d := by
  have h0 := ((Fact.out : HasWeightLinearityRules) ι ℝ ℝ F (fun _ => (0 : Connection ℝ)) (fun _ => (0 : Connection ℝ))).2.1
    _ _ _ d (hasWeight_bounded_const h1 hF hc) (Nat.zero_le _)
  have := (Fact.out : HasWeightBilinearRule) ι ℝ W W F (fun _ => (0 : Connection ℝ)) Γ Γ (ContinuousLinearMap.lsmul ℝ ℝ)
    hu.contDiffOn_connection (fun n x i u v => by simp) _ _ _ _ _ h0 hu
  simpa using this

theorem hasWeight_congr [Fact HasWeightLinearityRules] {u u' : ι → RealFourSpace → W} {w d : ℕ} (hu : F.HasWeight Γ u w d)
    (h : ∀ n, ∀ x ∈ F.domain n, u' n x = u n x) : F.HasWeight Γ u' w d :=
  ((Fact.out : HasWeightLinearityRules) ι W W F Γ Γ).1 _ _ _ _ hu h

theorem hasWeight_add [Fact HasWeightLinearityRules] {u u' : ι → RealFourSpace → W} {w d : ℕ} (hu : F.HasWeight Γ u w d)
    (hu' : F.HasWeight Γ u' w d) : F.HasWeight Γ (fun n x => u n x + u' n x) w d :=
  ((Fact.out : HasWeightLinearityRules) ι W W F Γ Γ).2.2.1 _ _ _ _ hu hu'

theorem hasWeight_sum [Fact HasWeightLinearityRules] {κ : Type} [Fintype κ] {u : κ → ι → RealFourSpace → W} {w d : ℕ}
    (hΓ : ∀ n, ContDiffOn ℝ ∞ (Γ n) (F.domain n)) (hu : ∀ a, F.HasWeight Γ (u a) w d) :
    F.HasWeight Γ (fun n x => ∑ a, u a n x) w d :=
  ((Fact.out : HasWeightLinearityRules) ι W W F Γ Γ).2.2.2.1 κ Finset.univ u w d hΓ fun a _ => hu a

theorem hasWeight_map [Fact HasWeightLinearityRules] {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
    {Γ' : ι → Connection W'} (L : W →L[ℝ] W') {u : ι → RealFourSpace → W} {w d : ℕ}
    (hΓ : ∀ n, ContDiffOn ℝ ∞ (Γ' n) (F.domain n)) (hL : ∀ n x i v, Γ' n x i (L v) = L (Γ n x i v))
    (hu : F.HasWeight Γ u w d) : F.HasWeight Γ' (fun n x => L (u n x)) w d :=
  ((Fact.out : HasWeightLinearityRules) ι W W' F Γ Γ').2.2.2.2.1 L u w d hΓ hL hu

theorem hasWeight_mono [Fact HasWeightLinearityRules] [Fact HasWeightMonotoneAndBoundedSections] (h1 : ∀ n d x t, F.jetBound n d x t → 1 ≤ t) {u : ι → RealFourSpace → W}
    {w d : ℕ} (hu : F.HasWeight Γ u w d) (w' d' : ℕ) (hw : w ≤ w') (hd : d ≤ d') : F.HasWeight Γ u w' d' :=
  ((Fact.out : HasWeightLinearityRules) ι W W F Γ Γ).2.1 _ _ _ _
    (((Fact.out : HasWeightMonotoneAndBoundedSections) ι W F Γ h1).1 _ _ _ _ hu hw) hd

theorem contDiffOn_associatedConnection (ρ : InfinitesimalGaugeAlgebra r s →L[ℝ] W →L[ℝ] W) {A : GaugePotential r s} {U : Set RealFourSpace}
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (associatedConnection ρ A) U :=
  contDiffOn_pi.2 fun i => (ρ ∘L piLpProj (InfinitesimalGaugeAlgebra r s) i).contDiff.comp_contDiffOn hA

theorem hasWeight_central_bounded [Fact HasWeightMonotoneAndBoundedSections] (h1 : ∀ n d x t, F.jetBound n d x t → 1 ≤ t) (hF : UniformlyBoundedFrames ⊤ F.domain F.frame)
    {A : ι → GaugePotential r s} (hA : ∀ n, ContDiffOn ℝ ∞ (A n) (F.domain n)) {η : ι → RealFourSpace → SelfDualTensor (InfinitesimalGaugeAlgebra r s)}
    (hη : ∀ k, UniformContDiffBound ⊤ F.domain k η)
    (hc : ∀ n x, ∀ g ∈ unitary (GaugeAmbientAlgebra r s), selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) (η n x) = η n x) (a : Fin 3) :
    F.HasWeight (fun n => adjointConnection (A n)) (fun n x => η n x a) 0 0 := by
  refine ((Fact.out : HasWeightMonotoneAndBoundedSections) ι _ F (fun n => adjointConnection (A n)) h1).2 hF |>.2.2 _ (fun k => ?_)
    (fun n => contDiffOn_associatedConnection InfinitesimalGaugeAlgebra.bracket (hA n))
    ⟨⨅ ξ, (InfinitesimalGaugeAlgebra.bracket ξ : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s).ker, fun n x => ?_, fun n x i v hv => ?_⟩
  · obtain ⟨C, hC⟩ := hη k
    refine ⟨‖piLpProj (InfinitesimalGaugeAlgebra r s) a‖ * C, hC.mono fun n hn => ⟨hn.1,
      (piLpProj (InfinitesimalGaugeAlgebra r s) a).contDiff.comp_contDiffOn hn.2.1, fun j hj y hy => ?_⟩⟩
    have := (piLpProj (InfinitesimalGaugeAlgebra r s) a).norm_iteratedFDeriv_comp_left (n := j)
      (hn.2.1.contDiffAt (hn.1.mem_nhds hy)) (by exact_mod_cast le_top)
    exact this.trans (mul_le_mul_of_nonneg_left (hn.2.2 j hj y hy) (norm_nonneg _))
  · refine (Submodule.mem_iInf _).2 fun ξ => bracket_eq_zero_of_forall_adjointAction_eq (fun g hg => ?_) ξ
    rw [← selfDualMap_one, hc n x g hg]
  · exact (Submodule.mem_iInf _).1 hv (A n x i)
end

end LocalCurvatureEstimates
end MonopoleEquations
