import MonopoleEquations.ConnectionsAndCurvature.SelfDualConnectionForms
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace TopologicalChargeComputation
variable {r s : ℕ}

def imCoordCLM (m : Fin 3) : ℍ →L[ℝ] ℝ := innerSL ℝ (imaginaryUnits m)
theorem imCoords_eq_imCoordCLM (p : ℍ) (m : Fin 3) : imCoords p m = imCoordCLM m p := QuaternionicConnectionTensor.imCoords_eq_inner p m

def replaceFactorComponents (f : Fin r) (sp : RealFourSpace → Fin 4 → ℍ) (A : GaugePotential r s) : GaugePotential r s := fun x =>
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun α =>
    Sum.elim (fun p : Fin r × Fin 3 => if p.1 = f then imCoords (sp x i) p.2 else A x i (.inl p))
      (fun b => A x i (.inr b)) α

theorem replaceFactorComponents_inl_self (f : Fin r) (sp : RealFourSpace → Fin 4 → ℍ) (A : GaugePotential r s) (x : RealFourSpace) (i : Fin 4)
    (m : Fin 3) : replaceFactorComponents f sp A x i (.inl (f, m)) = imCoords (sp x i) m := by simp [replaceFactorComponents]
theorem replaceFactorComponents_inl_of_ne {f h : Fin r} (hh : h ≠ f) (sp : RealFourSpace → Fin 4 → ℍ) (A : GaugePotential r s) (x : RealFourSpace)
    (i : Fin 4) (m : Fin 3) : replaceFactorComponents f sp A x i (.inl (h, m)) = A x i (.inl (h, m)) := by
  simp [replaceFactorComponents, hh]
theorem replaceFactorComponents_inr (f : Fin r) (sp : RealFourSpace → Fin 4 → ℍ) (A : GaugePotential r s) (x : RealFourSpace) (i : Fin 4) (b : Fin s) :
    replaceFactorComponents f sp A x i (.inr b) = A x i (.inr b) := by simp [replaceFactorComponents]

theorem contDiffOn_replaceFactorComponents {U : Set RealFourSpace} {f : Fin r} {sp : RealFourSpace → Fin 4 → ℍ} {A : GaugePotential r s}
    (hsp : ContDiffOn ℝ ∞ sp U) (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (replaceFactorComponents f sp A) U := by
  unfold replaceFactorComponents
  apply contDiffOn_toLp; intro i
  apply contDiffOn_toLp; intro α
  have hAi : ∀ β, ContDiffOn ℝ ∞ (fun y => A y i β) U := fun β =>
    contDiffOn_piLp_iff.1 (ConnectionCurvatureIdentities.contDiffOn_apply_of_contDiffOn hA i) β
  rcases α with ⟨h, m⟩ | b
  · by_cases hh : h = f
    · subst hh
      simp only [Sum.elim_inl, if_true, imCoords_eq_imCoordCLM]
      exact (imCoordCLM m).contDiff.comp_contDiffOn ((contDiffOn_pi.1 hsp) i)
    · simpa [hh] using hAi (.inl (h, m))
  · simpa using hAi (.inr b)

theorem transitionPotential_inl (e : Frame) (ψ : RealFourSpace → RealFourSpace) (k : RealFourSpace → SpinGaugeMonoid r s) (A' : GaugePotential r s) (x : RealFourSpace) (i : Fin 4)
    (h : Fin r) (m : Fin 3) : transitionPotential e ψ k A' x i (.inl (h, m)) =
      ∑ l, conjImMatrix ((k x).2.2.1 h) m l *
        (∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j * A' (ψ x) j (.inl (h, l))) -
      imCoords ((e.directionalDeriv i (SpinGaugeMonoid.gaugePart k) x * star (SpinGaugeMonoid.gaugePart k x)).1 h) m := by
  show (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x) (pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (ContinuousLinearMap.id ℝ _) (A' (ψ x)) i) -
    InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv i (SpinGaugeMonoid.gaugePart k) x * star (SpinGaugeMonoid.gaugePart k x))) (.inl (h, m)) = _
  rw [PiLp.sub_apply, InfinitesimalGaugeAlgebra.adjointAction_inl, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_inl]
  simp [pullbackTensorMap, SpinGaugeMonoid.gaugePart]

theorem transitionPotential_inr (e : Frame) (ψ : RealFourSpace → RealFourSpace) (k : RealFourSpace → SpinGaugeMonoid r s) (A' : GaugePotential r s) (x : RealFourSpace) (i : Fin 4)
    (b : Fin s) : transitionPotential e ψ k A' x i (.inr b) =
      ‖(k x).2.2.2 b‖ ^ 2 * (∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j * A' (ψ x) j (.inr b)) -
      ((e.directionalDeriv i (SpinGaugeMonoid.gaugePart k) x * star (SpinGaugeMonoid.gaugePart k x)).2 b).im := by
  show (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x) (pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (ContinuousLinearMap.id ℝ _) (A' (ψ x)) i) -
    InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv i (SpinGaugeMonoid.gaugePart k) x * star (SpinGaugeMonoid.gaugePart k x))) (.inr b) = _
  rw [PiLp.sub_apply, InfinitesimalGaugeAlgebra.adjointAction_inr, InfinitesimalGaugeAlgebra.ofGaugeAlgebra_inr]
  simp [pullbackTensorMap, SpinGaugeMonoid.gaugePart]

theorem imCoords_mul_mul_star (q S : ℍ) (hS : star S = -S) (m : Fin 3) :
    imCoords (q * S * star q) m = ∑ l, conjImMatrix q m l * imCoords S l := by
  conv_lhs => rw [← imaginaryQuaternion_imCoords hS, imaginaryQuaternion_eq_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, imCoords_eq_imCoordCLM, map_sum, map_smul,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [conjImMatrix, imCoords_eq_imCoordCLM, mul_comm]

theorem selfDualConnectionForm_transition (hT : ConnectionTransitionCovariance) {f : Fin r} {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace}
    {k : RealFourSpace → SpinGaugeMonoid r s} (htr : IsTransition e U e' U' ψ k) (hk : ∀ y ∈ U, (k y).2.2.1 f = (k y).1)
    {x : RealFourSpace} (hx : x ∈ U) (i : Fin 4) (m : Fin 3) :
    imCoords (e.selfDualConnectionForm x i) m = ∑ l, conjImMatrix ((k x).2.2.1 f) m l *
        (∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j * imCoords (e'.selfDualConnectionForm (ψ x) j) l) -
      imCoords ((e.directionalDeriv i (SpinGaugeMonoid.gaugePart k) x * star (SpinGaugeMonoid.gaugePart k x)).1 f) m := by
  have hU : IsOpen U := htr.isLocalIsometry.source_smoothOn.isOpen
  have hS : star (∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j • e'.selfDualConnectionForm (ψ x) j) =
      -(∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j • e'.selfDualConnectionForm (ψ x) j) := by
    simp [star_sum, Frame.star_selfDualConnectionForm, Finset.sum_neg_distrib]
  have hdk : DifferentiableAt ℝ k x :=
    (htr.contDiffOn.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdg : DifferentiableAt ℝ (SpinGaugeMonoid.gaugePart k) x := hdk.snd.snd
  have hD : (e.directionalDeriv i (SpinGaugeMonoid.gaugePart k) x * star (SpinGaugeMonoid.gaugePart k x)).1 f =
      e.directionalDeriv i (fun y => (k y).1) x * star (k x).1 := by
    have h1 := Frame.directionalDeriv_continuousLinearMap (e := e) ((ContinuousLinearMap.proj f).comp
      (ContinuousLinearMap.fst ℝ (Fin r → ℍ) (Fin s → ℂ))) hdg i
    have h2 : (fun y => ((ContinuousLinearMap.proj f).comp
        (ContinuousLinearMap.fst ℝ (Fin r → ℍ) (Fin s → ℂ))) (SpinGaugeMonoid.gaugePart k y)) =ᶠ[𝓝 x]
        (fun y => (k y).1) :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => hk y hy
    rw [Frame.directionalDeriv_congr h2] at h1
    simp only [Prod.fst_mul, Pi.mul_apply, Prod.fst_star, Pi.star_apply]
    rw [show (e.directionalDeriv i (SpinGaugeMonoid.gaugePart k) x).1 f = _ from h1.symm]
    simp [SpinGaugeMonoid.gaugePart, hk x hx]
  rw [(hT.connectionForm_eq_of_isTransition htr x hx i).1, hD, imCoords_eq_imCoordCLM, map_sub, ← imCoords_eq_imCoordCLM, ← imCoords_eq_imCoordCLM, imCoords_mul_mul_star _ _ hS, hk x hx]
  simp only [imCoords_eq_imCoordCLM, map_sum, map_smul, smul_eq_mul]

theorem replaceFactorComponents_transitionPotential (hT : ConnectionTransitionCovariance) {f : Fin r} {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace}
    {k : RealFourSpace → SpinGaugeMonoid r s} {A A' : GaugePotential r s} (htr : IsTransition e U e' U' ψ k)
    (hk : ∀ y ∈ U, (k y).2.2.1 f = (k y).1) (hAA : ∀ x ∈ U, A x = transitionPotential e ψ k A' x) :
    ∀ x ∈ U, replaceFactorComponents f e.selfDualConnectionForm A x = transitionPotential e ψ k (replaceFactorComponents f e'.selfDualConnectionForm A') x := by
  intro x hx
  ext i α
  rcases α with ⟨h, m⟩ | b
  · by_cases hh : h = f
    · subst hh
      rw [replaceFactorComponents_inl_self, transitionPotential_inl]
      simp only [replaceFactorComponents_inl_self]
      exact selfDualConnectionForm_transition hT htr hk hx i m
    · rw [replaceFactorComponents_inl_of_ne hh, hAA x hx, transitionPotential_inl, transitionPotential_inl]
      simp only [replaceFactorComponents_inl_of_ne hh]
  · rw [replaceFactorComponents_inr, hAA x hx, transitionPotential_inr, transitionPotential_inr]
    simp only [replaceFactorComponents_inr]

theorem exists_isConnection_eq_selfDualConnectionForm (hT : ConnectionTransitionCovariance) (hPE : ExistsConnection) {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
    [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
    (M : CompatibleMetric B) (f : Fin r) (hP : P.IsQuaternionicUnitary)
    (hk : ∀ a b, ∀ x ∈ 𝒜.overlap a b, (B.liftedTransition a b x).2.2.1 f = (B.liftedTransition a b x).1) :
    ∃ A, M.IsConnection A ∧ ∀ a x i m, A a x i (.inl (f, m)) = imCoords ((M.frame a).selfDualConnectionForm x i) m := by
  obtain ⟨A, hA⟩ := hPE M hP
  exact ⟨fun a => replaceFactorComponents f (M.frame a).selfDualConnectionForm (A a),
    ⟨fun a => contDiffOn_replaceFactorComponents (M.frame_isSmoothOn a).contDiffOn_selfDualConnectionForm (hA.smooth a),
      fun a b x hx => replaceFactorComponents_transitionPotential hT (M.isTransition a b) (fun y hy => hk a b y hy) (hA.eq_transitionPotential a b) x hx⟩,
    fun a x i m => replaceFactorComponents_inl_self _ _ _ _ _ _⟩

end TopologicalChargeComputation
end MonopoleEquations
