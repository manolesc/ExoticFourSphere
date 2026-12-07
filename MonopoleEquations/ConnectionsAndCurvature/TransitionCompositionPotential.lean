import MonopoleEquations.ConnectionsAndCurvature.TransitionCovarianceAndDeformation
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TransitionComposition
variable {r s : ℕ}

theorem star_fst_mul_fst_of_mem_unitary {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) : star k.1 * k.1 = 1 ∧ k.1 * star k.1 = 1 := by
  rw [Unitary.mem_iff] at hk
  exact ⟨congrArg Prod.fst hk.1, congrArg Prod.fst hk.2⟩
theorem star_snd_fst_mul_snd_fst_of_mem_unitary {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) : star k.2.1 * k.2.1 = 1 ∧ k.2.1 * star k.2.1 = 1 := by
  rw [Unitary.mem_iff] at hk
  exact ⟨congrArg (fun k : SpinGaugeMonoid r s => k.2.1) hk.1, congrArg (fun k : SpinGaugeMonoid r s => k.2.1) hk.2⟩
theorem gaugePart_mem_unitary {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) : k.2.2 ∈ unitary (GaugeAmbientAlgebra r s) := by
  rw [Unitary.mem_iff] at hk ⊢
  exact ⟨congrArg (fun k : SpinGaugeMonoid r s => k.2.2) hk.1, congrArg (fun k : SpinGaugeMonoid r s => k.2.2) hk.2⟩
theorem norm_fst_eq_one_of_mem_unitary {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) : ‖k.1‖ = 1 :=
  (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm _).1 (star_fst_mul_fst_of_mem_unitary hk).1
theorem norm_snd_eq_one_of_mem_unitary {k : SpinGaugeMonoid r s} (hk : k ∈ unitary (SpinGaugeMonoid r s)) : ‖k.2.1‖ = 1 :=
  (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm _).1 (star_snd_fst_mul_snd_fst_of_mem_unitary hk).1

section
variable [Fact LeftRightMulIsDoubleCover]
theorem leftRightMulCLM_mul (p q p' q' : ℍ) : leftRightMulCLM (p * p') (q * q') = leftRightMulCLM p q * leftRightMulCLM p' q' :=
  (Fact.out : LeftRightMulIsDoubleCover).1 p q p' q'
theorem leftRightMulCLM_one : leftRightMulCLM 1 1 = 1 := (Fact.out : LeftRightMulIsDoubleCover).2.1
theorem leftRightMulCLM_star_mul_self {p q : ℍ} (hp : star p * p = 1) (hq : star q * q = 1) :
    leftRightMulCLM (star p) (star q) * leftRightMulCLM p q = 1 := by
  rw [← leftRightMulCLM_mul, hp, hq, leftRightMulCLM_one]
theorem frameChange_mul_comp (k k' : RealFourSpace → SpinGaugeMonoid r s) (ψ : RealFourSpace → RealFourSpace) (x : RealFourSpace) :
    SpinGaugeMonoid.frameChange (fun x => k x * k' (ψ x)) x = SpinGaugeMonoid.frameChange k' (ψ x) ∘L SpinGaugeMonoid.frameChange k x := by
  unfold SpinGaugeMonoid.frameChange
  simp only [Prod.fst_mul, Prod.snd_mul, star_mul]
  exact leftRightMulCLM_mul _ _ _ _
end

theorem transitionPotential_apply (e : Frame) (ψ : RealFourSpace → RealFourSpace) (k : RealFourSpace → SpinGaugeMonoid r s) (A' : GaugePotential r s) (x : RealFourSpace) :
    transitionPotential e ψ k A' x = pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x)) (A' (ψ x)) -
      WithLp.toLp 2 (fun i => InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e.directionalDeriv i (SpinGaugeMonoid.gaugePart k) x * star (SpinGaugeMonoid.gaugePart k x))) := by
  ext i
  simp [transitionPotential, gaugeTransform, pullbackPotential, cotangentTensorMap_apply, map_sum, map_smul]

section
variable [Fact LocalIsometryNaturality] [Fact LeftRightMulIsDoubleCover]
variable {e e' e'' : Frame} {U U' U'' : Set RealFourSpace} {ψ ψ' : RealFourSpace → RealFourSpace} {k k' : RealFourSpace → SpinGaugeMonoid r s}

theorem isTransition_mono {U₁ : Set RealFourSpace} (h : IsTransition e U e' U' ψ k) (hU : IsOpen U₁) (hs : U₁ ⊆ U) :
    IsTransition e U₁ e' U' ψ k :=
  ⟨⟨h.isLocalIsometry.source_smoothOn.mono hU hs, h.isLocalIsometry.target_smoothOn, h.isLocalIsometry.contDiffOn.mono hs, h.isLocalIsometry.mapsTo.mono_left hs,
    fun x hx => h.isLocalIsometry.norm_frameChange_apply x (hs hx), fun x hx => h.isLocalIsometry.fderiv_comp_frame_eq x (hs hx)⟩, h.contDiffOn.mono hs,
    fun x hx => h.mem_unitary x (hs hx)⟩

theorem isTransition_comp (h : IsTransition e U e' U' ψ k) (h' : IsTransition e' U' e'' U'' ψ' k') :
    IsTransition e U e'' U'' (ψ' ∘ ψ) (fun x => k x * k' (ψ x)) := by
  have hI := (Fact.out : LocalIsometryNaturality).isLocalIsometry_comp h.isLocalIsometry h'.isLocalIsometry
  have hO : (fun x => SpinGaugeMonoid.frameChange k' (ψ x) ∘L SpinGaugeMonoid.frameChange k x) = SpinGaugeMonoid.frameChange (fun x => k x * k' (ψ x)) :=
    funext fun x => (frameChange_mul_comp k k' ψ x).symm
  rw [hO] at hI
  exact ⟨hI, h.contDiffOn.mul (h'.contDiffOn.comp h.isLocalIsometry.contDiffOn h.isLocalIsometry.mapsTo),
    fun x hx => mul_mem (h.mem_unitary x hx) (h'.mem_unitary _ (h.isLocalIsometry.mapsTo hx))⟩

theorem contDiffOn_gaugePart (h : IsTransition e U e' U' ψ k) : ContDiffOn ℝ ∞ (SpinGaugeMonoid.gaugePart k) U :=
  h.contDiffOn.snd.snd

theorem star_deriv_gaugePart_mul_star_eq_neg (h : IsTransition e U e' U' ψ k) {x : RealFourSpace} (hx : x ∈ U) (i : Fin 4) :
    star (e.directionalDeriv i (SpinGaugeMonoid.gaugePart k) x * star (SpinGaugeMonoid.gaugePart k x)) = -(e.directionalDeriv i (SpinGaugeMonoid.gaugePart k) x * star (SpinGaugeMonoid.gaugePart k x)) := by
  have hd : DifferentiableAt ℝ (SpinGaugeMonoid.gaugePart k) x := h.isLocalIsometry.source_smoothOn.differentiableAt (contDiffOn_gaugePart h) hx
  have hu : ∀ᶠ y in 𝓝 x, SpinGaugeMonoid.gaugePart k y ∈ unitary (GaugeAmbientAlgebra r s) :=
    Filter.mem_of_superset (h.isLocalIsometry.source_smoothOn.isOpen.mem_nhds hx) fun y hy => gaugePart_mem_unitary (h.mem_unitary y hy)
  exact (star_fderiv_mul_star_eq_neg_of_unitary hd.hasFDerivAt hu (e.basisVector i x)).1

theorem transitionPotential_comp (h : IsTransition e U e' U' ψ k) (h' : IsTransition e' U' e'' U'' ψ' k') (A'' : GaugePotential r s)
    {x : RealFourSpace} (hx : x ∈ U) :
    transitionPotential e ψ k (transitionPotential e' ψ' k' A'') x =
      transitionPotential e (ψ' ∘ ψ) (fun x => k x * k' (ψ x)) A'' x := by
  have hy : ψ x ∈ U' := h.isLocalIsometry.mapsTo hx
  have hg : DifferentiableAt ℝ (SpinGaugeMonoid.gaugePart k) x := h.isLocalIsometry.source_smoothOn.differentiableAt (contDiffOn_gaugePart h) hx
  have hg' : DifferentiableAt ℝ (SpinGaugeMonoid.gaugePart k') (ψ x) := h'.isLocalIsometry.source_smoothOn.differentiableAt (contDiffOn_gaugePart h') hy
  have hψ : DifferentiableAt ℝ ψ x := h.isLocalIsometry.source_smoothOn.differentiableAt h.isLocalIsometry.contDiffOn hx
  have hdc := (Fact.out : LocalIsometryNaturality).directionalDeriv_comp h.isLocalIsometry x hx hg'
  have hu' : SpinGaugeMonoid.gaugePart k' (ψ x) * star (SpinGaugeMonoid.gaugePart k' (ψ x)) = 1 :=
    (Unitary.mem_iff.1 (gaugePart_mem_unitary (h'.mem_unitary _ hy))).2
  rw [transitionPotential_apply, transitionPotential_apply, transitionPotential_apply, map_sub, ← ContinuousLinearMap.comp_apply (pullbackTensorMap _ _),
    ((Fact.out : LocalIsometryNaturality).cotangentTensorMap_comp _ _ _ _).1, ← frameChange_mul_comp,
    show InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x) ∘L InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k' (ψ x)) = InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x * SpinGaugeMonoid.gaugePart k' (ψ x)) from
      (InfinitesimalGaugeAlgebra.adjointAction_mul _ _).symm, sub_sub]
  congr 1
  ext i : 1
  have hK : e.directionalDeriv i (SpinGaugeMonoid.gaugePart fun x => k x * k' (ψ x)) x =
      e.directionalDeriv i (SpinGaugeMonoid.gaugePart k) x * SpinGaugeMonoid.gaugePart k' (ψ x) + SpinGaugeMonoid.gaugePart k x * ∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j • e'.directionalDeriv j (SpinGaugeMonoid.gaugePart k') (ψ x) := by
    rw [← hdc i]
    exact Frame.directionalDeriv_mul hg (hg'.comp x hψ) i
  have hAd : ∀ j, InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart k x) (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (e'.directionalDeriv j (SpinGaugeMonoid.gaugePart k') (ψ x) * star (SpinGaugeMonoid.gaugePart k' (ψ x)))) =
      InfinitesimalGaugeAlgebra.ofGaugeAlgebra (SpinGaugeMonoid.gaugePart k x * (e'.directionalDeriv j (SpinGaugeMonoid.gaugePart k') (ψ x) * star (SpinGaugeMonoid.gaugePart k' (ψ x))) * star (SpinGaugeMonoid.gaugePart k x)) := by
    intro j; rw [GaugeAlgebraBracketFormulas.adjointAction_def, InfinitesimalGaugeAlgebra.toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg (star_deriv_gaugePart_mul_star_eq_neg h' hy j)]
  simp only [PiLp.add_apply, cotangentTensorMap_apply, hAd]
  rw [hK, show SpinGaugeMonoid.gaugePart (fun x => k x * k' (ψ x)) x = SpinGaugeMonoid.gaugePart k x * SpinGaugeMonoid.gaugePart k' (ψ x) from rfl]
  simp only [← map_smul, ← map_sum, ← map_add]
  congr 1
  have e1 : e.directionalDeriv i (SpinGaugeMonoid.gaugePart k) x * SpinGaugeMonoid.gaugePart k' (ψ x) * (star (SpinGaugeMonoid.gaugePart k' (ψ x)) * star (SpinGaugeMonoid.gaugePart k x)) =
      e.directionalDeriv i (SpinGaugeMonoid.gaugePart k) x * star (SpinGaugeMonoid.gaugePart k x) := by
    rw [mul_assoc, ← mul_assoc (SpinGaugeMonoid.gaugePart k' (ψ x)), hu', one_mul]
  have e2 : SpinGaugeMonoid.gaugePart k x * (∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j • e'.directionalDeriv j (SpinGaugeMonoid.gaugePart k') (ψ x)) *
      (star (SpinGaugeMonoid.gaugePart k' (ψ x)) * star (SpinGaugeMonoid.gaugePart k x)) = ∑ j, SpinGaugeMonoid.frameChange k x (EuclideanSpace.single i 1) j •
      (SpinGaugeMonoid.gaugePart k x * (e'.directionalDeriv j (SpinGaugeMonoid.gaugePart k') (ψ x) * star (SpinGaugeMonoid.gaugePart k' (ψ x))) * star (SpinGaugeMonoid.gaugePart k x)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [star_mul, add_mul, e1, e2, add_comm]
end

end TransitionComposition
end MonopoleEquations
