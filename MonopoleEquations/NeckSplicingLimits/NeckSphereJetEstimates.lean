import MonopoleEquations.NeckSplicingLimits.NeckSphereUnitaryBounds
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.NeckSphereBounds
open MonopoleEquations

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem norm_fst_le_norm (u : DeformationDomainFiber r s V) : ‖u.fst‖ ≤ ‖u‖ := by apply WithLp.norm_fst_le

theorem iteratedCovariantDerivNormSq_one {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W)
    (u : RealFourSpace → W) (x : RealFourSpace) : iteratedCovariantDerivNormSq e Γ 1 u x = ∑ I : Fin 1 → Fin 4, ‖covariantDerivAlong e Γ (I 0) u x‖ ^ 2 := by
  simp [iteratedCovariantDerivNormSq, List.ofFn_succ, iteratedCovariantDerivAlong]

theorem jetDensity_zero_nonneg {C : ℕ → ℝ → ℝ} {K : ℕ → ℝ} {e : Frame} {A : GaugePotential r s} {U : Set RealFourSpace}
    {j : ℕ → RealFourSpace → ℝ} (h : JetDensityControl C K e A U j) : ∀ x ∈ U, 0 ≤ j 0 x := fun x hx =>
  le_trans (by unfold iteratedCovariantDerivNormSq; positivity) (h.iteratedDerivNormSq_fieldStrength_le 0 x hx)

theorem norm_and_jet_fst_sum_smul_le {N : ℕ} (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (O : Set RealFourSpace) (hO : IsOpen O)
    (γ : StandardInnerSpace N) (hγ : ‖γ‖ ≤ 1) (w : Fin N → RealFourSpace → DeformationDomainFiber r s V) (hw : ∀ k, ContDiffOn ℝ ∞ (w k) O)
    (K0 : ℝ) (j0 : RealFourSpace → ℝ) (hbd : ∀ k, ∀ x ∈ O, ‖w k x‖ ≤ K0)
    (hjet : ∀ k, ∀ x ∈ O, iteratedCovariantDerivNormSq e (P.domainFiberConnection e A) 1 (w k) x ≤ K0 * (1 + j0 x)) :
    ∀ x ∈ O, ‖(∑ k, γ k • w k x).fst‖ ≤ N * K0 ∧
      iteratedCovariantDerivNormSq e (P.positiveSpinorConnection e A) 1 (fun y => (∑ k, γ k • w k y).fst) x ≤ (N : ℝ) ^ 2 * (K0 * (1 + j0 x)) := by
  intro x hx
  have hg : ∀ k, |γ k| ≤ 1 := fun k => by
    have := (PiLp.norm_apply_le γ k).trans hγ
    rwa [Real.norm_eq_abs] at this
  have hdw : ∀ k, DifferentiableAt ℝ (w k) x := fun k =>
    ((hw k).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  constructor
  · refine (norm_fst_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    calc ∑ k, ‖γ k • w k x‖ ≤ ∑ _k : Fin N, K0 := Finset.sum_le_sum fun k _ => by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hg k)).trans (hbd k x hx)
      _ = N * K0 := by simp
  · have hb : ∀ I : Fin 1 → Fin 4, ‖covariantDerivAlong e (P.positiveSpinorConnection e A) (I 0) (fun y => (∑ k, γ k • w k y).fst) x‖ ≤
        ∑ k, ‖covariantDerivAlong e (P.domainFiberConnection e A) (I 0) (w k) x‖ := by
      intro I
      rw [covariantDerivAlong_fst P e A (I 0) (fun y => ∑ k, γ k • w k y) x
        (DifferentiableAt.fun_sum fun k _ => (hdw k).const_smul (γ k)),
        covariantDerivAlong_sum_smul e _ (I 0) (fun k => γ k) w x hdw]
      refine (norm_fst_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hg k)
    rw [iteratedCovariantDerivNormSq_one]
    calc ∑ I : Fin 1 → Fin 4, ‖covariantDerivAlong e (P.positiveSpinorConnection e A) (I 0) (fun y => (∑ k, γ k • w k y).fst) x‖ ^ 2
        ≤ ∑ I : Fin 1 → Fin 4, (N : ℝ) * ∑ k, ‖covariantDerivAlong e (P.domainFiberConnection e A) (I 0) (w k) x‖ ^ 2 := by
          refine Finset.sum_le_sum fun I _ => ?_
          calc _ ≤ (∑ k, ‖covariantDerivAlong e (P.domainFiberConnection e A) (I 0) (w k) x‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (hb I) 2
            _ ≤ _ := by
                simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
                  (f := fun k => ‖covariantDerivAlong e (P.domainFiberConnection e A) (I 0) (w k) x‖)
      _ = N * ∑ k, iteratedCovariantDerivNormSq e (P.domainFiberConnection e A) 1 (w k) x := by
          rw [← Finset.mul_sum, Finset.sum_comm]; simp only [iteratedCovariantDerivNormSq_one]
      _ ≤ N * ∑ _k : Fin N, K0 * (1 + j0 x) := by
          gcongr with k; exact hjet k x hx
      _ = (N : ℝ) ^ 2 * (K0 * (1 + j0 x)) := by simp; ring

theorem le_sq_mul_abs_add_mul_abs {N K0 t a b : ℝ} (hN : 0 ≤ N) (ht : 0 ≤ t) (ha : a ≤ N * K0)
    (hb : b ≤ N ^ 2 * (K0 * (1 + t))) :
    a ≤ N ^ 2 * |K0| + N * |K0| ∧ b ≤ (N ^ 2 * |K0| + N * |K0|) * (1 + t) := by
  have h1 : K0 ≤ |K0| := le_abs_self _
  have h2 : 0 ≤ |K0| := abs_nonneg _
  have h3 : N * K0 ≤ N * |K0| := mul_le_mul_of_nonneg_left h1 hN
  have h4 : 0 ≤ N ^ 2 * |K0| := mul_nonneg (sq_nonneg N) h2
  have h5 : N ^ 2 * (K0 * (1 + t)) ≤ N ^ 2 * (|K0| * (1 + t)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by linarith)) (sq_nonneg N)
  have h6 : 0 ≤ N * |K0| * (1 + t) := mul_nonneg (mul_nonneg hN h2) (by linarith)
  constructor
  · linarith
  · nlinarith

theorem norm_parameter_le_one_of_spinorParameterInner_le_one {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V}
    {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {N : ℕ} (ξ : ThickenedTargetSpace 𝒜 V N) (h : ThickeningChoice.spinorParameterInner M ξ ξ ≤ 1) :
    ‖ξ.2.1‖ ≤ 1 := by
  unfold ThickeningChoice.spinorParameterInner at h
  have h1 : 0 ≤ M.frameGeometry.integral fun a x => ⟪ξ.1 a x, ξ.1 a x⟫ :=
    integral_nonneg fun _ => real_inner_self_nonneg
  have h2 : (0 : ℝ) ≤ ⟪ξ.2.2, ξ.2.2⟫ := real_inner_self_nonneg
  rw [real_inner_self_eq_norm_sq] at h
  have h3 : ‖ξ.2.1‖ ^ 2 ≤ 1 := by linarith
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h3

theorem contDiffOn_fst_sum_smul {N : ℕ} (O : Set RealFourSpace) (γ : StandardInnerSpace N) (w : Fin N → RealFourSpace → DeformationDomainFiber r s V)
    (hw : ∀ k, ContDiffOn ℝ ∞ (w k) O) : ContDiffOn ℝ ∞ (fun y => (∑ k, γ k • w k y).fst) O := by
  have h1 : ContDiffOn ℝ ∞ (fun y => ∑ k, γ k • w k y) O :=
    ContDiffOn.sum fun k _ => (hw k).const_smul (γ k)
  exact (orthogonalSumFst V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))).contDiff.comp_contDiffOn h1

end MonopoleEquations.NeckSphereBounds
