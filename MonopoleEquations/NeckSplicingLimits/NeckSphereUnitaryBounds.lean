import MonopoleEquations.NeckSplicingLimits.LinearizedBubbleTree
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.NeckSphereBounds
open MonopoleEquations

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem norm_groupAction_quaternionMul {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s))
    {p : ℍ} (hp : ‖p‖ = 1) (w : V) : ‖P.groupAction g (P.quaternionMul p w)‖ = ‖w‖ := by
  have h1 : ∀ u : V, ‖P.groupAction g u‖ = ‖u‖ := by
    intro u
    have : ‖P.groupAction g u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hP.inner_groupAction_left,
        ← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul, Unitary.star_mul_self_of_mem hg, hP.groupAction_one]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  have h2 : ‖P.quaternionMul p w‖ = ‖w‖ := by
    have : ‖P.quaternionMul p w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hP.inner_quaternionMul_left,
        ← ContinuousLinearMap.mul_apply, ← hP.quaternionMul_mul, Quaternion.star_mul_self,
        Quaternion.normSq_eq_norm_mul_self, hp]
      simp [hP.quaternionMul_one]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  rw [h1, h2]

theorem exists_norm_le_of_tendstoSmoothLocally (hC : TendstoSmoothLocallyProperties) {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {l : Filter ι} {U K : Set RealFourSpace} {f : ι → RealFourSpace → W} {g : RealFourSpace → W}
    (h : TendstoSmoothLocally l U f g) (hK : K ⊆ U) (hKc : IsCompact K) :
    ∃ M, ∀ᶠ n in l, ∀ y ∈ K, ‖f n y‖ ≤ M := by
  have hu := (((hC ι RealFourSpace W U f g).1 l h).2.2.2.1 K hK hKc).1
  obtain ⟨C, hCb⟩ := hKc.exists_bound_of_continuousOn (h.contDiffOn.continuousOn.mono hK)
  refine ⟨C + 1, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu 1 one_pos] with n hn y hy
  have h1 := hn y hy
  rw [dist_eq_norm] at h1
  have h2 := hCb y hy
  calc ‖f n y‖ = ‖g y - (g y - f n y)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖g y‖ + ‖g y - f n y‖ := norm_sub_le _ _
    _ ≤ C + 1 := by linarith

theorem eventually_mem_unitary_of_isCompact {ι : Type} {l : Filter ι} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {U K : Set RealFourSpace}
    (h : EventuallyUnitaryLocally l g U) (hK : K ⊆ U) (hKc : IsCompact K) :
    ∀ᶠ n in l, ∀ y ∈ K, g n y ∈ unitary (GaugeAmbientAlgebra r s) := by
  refine hKc.induction_on (p := fun t => ∀ᶠ n in l, ∀ y ∈ t, g n y ∈ unitary (GaugeAmbientAlgebra r s))
    (by simp) (fun t t' ht h' => h'.mono fun n hn y hy => hn y (ht hy))
    (fun t t' ht ht' => (ht.and ht').mono fun n hn y hy => hy.elim (hn.1 y) (hn.2 y)) ?_
  intro x hx
  obtain ⟨ρ, hρ, hev⟩ := h x (hK hx)
  exact ⟨ball x ρ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hρ),
    hev.mono fun n hn y hy => hn.mem_unitary y hy⟩

theorem exists_bounded_preimage_of_tendsto_isInvertible {ι : Type} {l : Filter ι} {L : ι → RealFourSpace →L[ℝ] RealFourSpace} {L₀ : RealFourSpace →L[ℝ] RealFourSpace}
    (hL : Tendsto L l (𝓝 L₀)) (h0 : L₀.IsInvertible) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in l, ∀ w : RealFourSpace, ∃ y, L n y = w ∧ ‖y‖ ≤ C * ‖w‖ ∧ ‖w‖ ≤ C * ‖y‖ := by
  obtain ⟨E, hE⟩ := h0
  let u : (RealFourSpace →L[ℝ] RealFourSpace)ˣ := ⟨E, E.symm, by ext x; simp, by ext x; simp⟩
  have hu : (u : RealFourSpace →L[ℝ] RealFourSpace) = L₀ := hE
  have hopen : ∀ᶠ n in l, IsUnit (L n) :=
    hL.eventually (Units.isOpen.mem_nhds (show IsUnit L₀ from hu ▸ u.isUnit))
  have hinv : Tendsto (fun n => Ring.inverse (L n)) l (𝓝 (Ring.inverse L₀)) := by
    have := (NormedRing.inverse_continuousAt u).tendsto
    rw [hu] at this
    exact this.comp hL
  set C := max 1 (max (‖L₀‖ + 1) (‖Ring.inverse L₀‖ + 1)) with hCdef
  refine ⟨C, le_max_left _ _, ?_⟩
  have hb1 : ∀ᶠ n in l, ‖L n‖ < ‖L₀‖ + 1 :=
    ((continuous_norm.tendsto L₀).comp hL).eventually (gt_mem_nhds (lt_add_one _))
  have hb2 : ∀ᶠ n in l, ‖Ring.inverse (L n)‖ < ‖Ring.inverse L₀‖ + 1 :=
    ((continuous_norm.tendsto _).comp hinv).eventually (gt_mem_nhds (lt_add_one _))
  have hC1 : ‖L₀‖ + 1 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC2 : ‖Ring.inverse L₀‖ + 1 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  filter_upwards [hopen, hb1, hb2] with n hn h1 h2 w
  have hw : L n (Ring.inverse (L n) w) = w := by
    rw [← ContinuousLinearMap.mul_apply, Ring.mul_inverse_cancel _ hn]; rfl
  refine ⟨Ring.inverse (L n) w, hw, ?_, ?_⟩
  · calc ‖Ring.inverse (L n) w‖ ≤ ‖Ring.inverse (L n)‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖w‖ := by gcongr; linarith
  · calc ‖w‖ = ‖L n (Ring.inverse (L n) w)‖ := by rw [hw]
      _ ≤ ‖L n‖ * ‖Ring.inverse (L n) w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖Ring.inverse (L n) w‖ := by gcongr; linarith

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem covariantDerivAlong_sum_smul {N : ℕ} (e : Frame) (Γ : Connection W) (i : Fin 4) (γ : Fin N → ℝ) (w : Fin N → RealFourSpace → W)
    (x : RealFourSpace) (hw : ∀ k, DifferentiableAt ℝ (w k) x) :
    covariantDerivAlong e Γ i (fun y => ∑ k, γ k • w k y) x = ∑ k, γ k • covariantDerivAlong e Γ i (w k) x := by
  have hd : HasFDerivAt (fun y => ∑ k, γ k • w k y) (∑ k, γ k • fderiv ℝ (w k) x) x :=
    HasFDerivAt.fun_sum fun k _ => (hw k).hasFDerivAt.const_smul (γ k)
  simp only [covariantDerivAlong, Frame.directionalDeriv, hd.fderiv, map_sum, map_smul, ContinuousLinearMap.coe_sum',
    ContinuousLinearMap.coe_smul', Finset.sum_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib]

theorem covariantDerivAlong_fst (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (i : Fin 4) (u : RealFourSpace → DeformationDomainFiber r s V) (x : RealFourSpace)
    (hu : DifferentiableAt ℝ u x) :
    covariantDerivAlong e (P.positiveSpinorConnection e A) i (fun y => (u y).fst) x = (covariantDerivAlong e (P.domainFiberConnection e A) i u x).fst := by
  have hd0 := (orthogonalSumFst V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))).hasFDerivAt.comp x hu.hasFDerivAt
  have hd : HasFDerivAt (fun y => (u y).fst) ((orthogonalSumFst V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))).comp
      (fderiv ℝ u x)) x := hd0
  simp only [covariantDerivAlong, Frame.directionalDeriv, hd.fderiv]
  rfl
end

end MonopoleEquations.NeckSphereBounds
