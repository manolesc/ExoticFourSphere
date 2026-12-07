import MonopoleEquations.LinearizationLimits.GaugeActionConvergence
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace GaugeActionIntegralConvergence

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {U : Set RealFourSpace}

theorem top_add_one_le_top : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
  exact_mod_cast le_of_eq (top_add (1 : ℕ∞))

theorem contDiffOn_fderiv_right (hU : IsOpen U) {F : ℝ × RealFourSpace → A} (h : ContDiffOn ℝ ∞ F (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fun y => F (z.1, y)) z.2) (univ ×ˢ U) := by
  rintro ⟨t, x⟩ ⟨-, hx⟩
  have hS : univ ×ˢ U ∈ 𝓝 (t, x) := (isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hx⟩
  have hF : ContDiffAt ℝ ∞ F (t, x) := h.contDiffAt hS
  refine ContDiffAt.contDiffWithinAt ?_
  refine ContDiffAt.fderiv (f := fun (z : ℝ × RealFourSpace) y => F (z.1, y)) (g := Prod.snd) ?_ contDiffAt_snd
    top_add_one_le_top
  have hg : ContDiff ℝ ∞ (fun p : (ℝ × RealFourSpace) × RealFourSpace => (p.1.1, p.2)) := by fun_prop
  exact hF.comp (x := ((t, x), x)) hg.contDiffAt

theorem det_ne_zero_of_isInvertible {L : RealFourSpace →L[ℝ] RealFourSpace} (h : L.IsInvertible) : L.det ≠ 0 := by
  obtain ⟨M, rfl⟩ := h
  exact M.toLinearEquiv.isUnit_det'.ne_zero

variable {e : ℝ → Frame} (hU : IsOpen U) (he : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => e z.1 z.2) (univ ×ˢ U))
  (hinv : ∀ t, ∀ x ∈ U, (e t x).IsInvertible)
include he

theorem contDiffOn_basisVector (i : Fin 4) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).basisVector i z.2) (univ ×ˢ U) :=
  he.clm_apply contDiffOn_const

include hU hinv in
theorem contDiffOn_coframe : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).coframe z.2) (univ ×ˢ U) := by
  rintro ⟨t, x⟩ ⟨-, hx⟩
  obtain ⟨M, hM⟩ := hinv t x hx
  have hS : univ ×ˢ U ∈ 𝓝 (t, x) := (isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hx⟩
  have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (e t x) := hM ▸ contDiffAt_map_inverse M
  exact (h1.comp (t, x) (he.contDiffAt hS)).contDiffWithinAt

include hU hinv in
theorem contDiffOn_structureCoeff (i j k : Fin 4) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).structureCoeff i j k z.2) (univ ×ˢ U) := by
  have hb : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace =>
      VectorField.lieBracket ℝ ((e z.1).basisVector i) ((e z.1).basisVector j) z.2) (univ ×ˢ U) :=
    ((contDiffOn_fderiv_right hU (contDiffOn_basisVector he j)).clm_apply (contDiffOn_basisVector he i)).sub
      ((contDiffOn_fderiv_right hU (contDiffOn_basisVector he i)).clm_apply (contDiffOn_basisVector he j))
  exact ((contDiffOn_piLp 2).mp ((contDiffOn_coframe hU he hinv).clm_apply hb)) k

include hU hinv in
theorem contDiffOn_connectionCoeff (i j k : Fin 4) : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (e z.1).connectionCoeff i j k z.2) (univ ×ˢ U) :=
  (((contDiffOn_structureCoeff hU he hinv i j k).sub (contDiffOn_structureCoeff hU he hinv i k j)).sub (contDiffOn_structureCoeff hU he hinv j k i)).div_const 2

include hinv in
theorem continuousOn_volumeDensity : ContinuousOn (fun z : ℝ × RealFourSpace => (e z.1).volumeDensity z.2) (univ ×ˢ U) := by
  have hd : ContinuousOn (fun z : ℝ × RealFourSpace => (e z.1 z.2).det) (univ ×ˢ U) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn he.continuousOn
  exact (hd.abs).inv₀ fun z hz => abs_ne_zero.mpr (det_ne_zero_of_isInvertible (hinv z.1 z.2 hz.2))

include hU hinv in
theorem continuousOn_selfDualConnectionForm (i : Fin 4) : ContinuousOn (fun z : ℝ × RealFourSpace => (e z.1).selfDualConnectionForm z.2 i) (univ ×ˢ U) := by
  unfold Frame.selfDualConnectionForm
  exact continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun k _ =>
    (((contDiffOn_connectionCoeff hU he hinv i j k).continuousOn).div_const 4).smul continuousOn_const
end

theorem exists_bound_of_continuousOn_prod_compact {W : Type} [NormedAddCommGroup W] {U K : Set RealFourSpace} {g : ℝ × RealFourSpace → W}
    (hg : ContinuousOn g (univ ×ˢ U)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C, ∀ t ∈ Icc (-1 : ℝ) 2, ∀ x ∈ K, ‖g (t, x)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hg.mono (prod_mono (subset_univ (Icc (-1 : ℝ) 2)) hKU))
  exact ⟨C, fun t ht x hx => hC (t, x) ⟨ht, hx⟩⟩

theorem eventually_forall_abs_sub_le_of_tendsto {ι : Type} {l : Filter ι} {tn : ι → ℝ} {t' : ℝ} (ht : Tendsto tn l (𝓝 t')) {U K : Set RealFourSpace}
    {g : ℝ × RealFourSpace → ℝ} (hU : IsOpen U) (hg : ContinuousOn g (univ ×ˢ U)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∀ δ > 0, ∀ᶠ n in l, ∀ x ∈ K, |g (tn n, x) - g (t', x)| ≤ δ := by
  intro δ hδ
  refine ht.eventually (p := fun t => ∀ x ∈ K, |g (t, x) - g (t', x)| ≤ δ) ?_
  refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
  have h1 : ContinuousAt g (t', y) :=
    hg.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hKU hy⟩)
  have h2 : ContinuousAt (fun z : ℝ × RealFourSpace => g (t', z.2)) (t', y) :=
    ContinuousAt.comp (g := g) (f := fun z : ℝ × RealFourSpace => (t', z.2)) h1 (by fun_prop)
  have h3 : ContinuousAt (fun z : ℝ × RealFourSpace => |g z - g (t', z.2)|) (t', y) := (h1.sub h2).abs
  exact h3.eventually (eventually_le_nhds (by simpa using hδ))

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def connectionCoefficient (P : QuaternionicRepresentation r s V) (z : ℍ × InfinitesimalGaugeAlgebra r s) : DeformationDomainFiber r s V →L[ℝ] DeformationDomainFiber r s V :=
  Connection.orthogonalSum (fun _ _ => P.quaternionMul z.1 + P.infinitesimalAction z.2) (Connection.orthogonalSum (fun _ _ => InfinitesimalGaugeAlgebra.bracket z.2)
    (Connection.imaginaryTensor (fun _ _ => InfinitesimalGaugeAlgebra.bracket z.2) fun _ _ => z.1)) 0 0

omit [FiniteDimensional ℝ V] in
theorem domainFiberConnection_eq_connectionCoefficient (P : QuaternionicRepresentation r s V) (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (i : Fin 4) :
    P.domainFiberConnection e A x i = connectionCoefficient P (e.selfDualConnectionForm x i, A x i) := rfl

theorem continuous_connectionCoefficient (P : QuaternionicRepresentation r s V) : Continuous (connectionCoefficient P) := by
  refine continuous_clm_apply.mpr fun v => ?_
  have hq : ∀ a, Continuous fun q : ℍ => imCoords q a := by
    intro a
    fin_cases a
    · exact Quaternion.continuous_imI
    · exact Quaternion.continuous_imJ
    · exact Quaternion.continuous_imK
  have : (fun z => connectionCoefficient P z v) = fun z => WithLp.toLp 2 (P.quaternionMul z.1 v.fst + P.infinitesimalAction z.2 v.fst,
      WithLp.toLp 2 (InfinitesimalGaugeAlgebra.bracket z.2 v.snd.fst, WithLp.toLp 2 fun a => InfinitesimalGaugeAlgebra.bracket z.2 (v.snd.snd a) +
        ∑ b, imCoords (z.1 * imaginaryUnits b - imaginaryUnits b * z.1) a • v.snd.snd b)) := by
    funext z
    simp only [connectionCoefficient, Connection.orthogonalSum, Connection.imaginaryTensor, orthogonalSumProd, piLpCLM]
    simp [orthogonalSumFst, orthogonalSumSnd]
  rw [this]
  refine (WithLp.prod_continuous_toLp 2 _ _).comp (Continuous.prodMk (by fun_prop) ?_)
  refine (WithLp.prod_continuous_toLp 2 _ _).comp (Continuous.prodMk (by fun_prop) ?_)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => Continuous.add (by fun_prop) ?_)
  exact continuous_finsetSum _ fun b _ => ((hq a).comp (by fun_prop)).smul continuous_const

theorem exists_norm_connectionCoefficient_le (P : QuaternionicRepresentation r s V) (c : ℝ) : ∃ C, ∀ q ξ, ‖q‖ ≤ c → ‖ξ‖ ≤ c → ‖connectionCoefficient P (q, ξ)‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℍ) c).prod (isCompact_closedBall (0 : InfinitesimalGaugeAlgebra r s) c)
    ).exists_bound_of_continuousOn (continuous_connectionCoefficient P).continuousOn
  exact ⟨C, fun q ξ hq hξ => hC (q, ξ) ⟨mem_closedBall_zero_iff.mpr hq, mem_closedBall_zero_iff.mpr hξ⟩⟩

theorem eventually_forall_exists_isSmoothUnitaryOn {ι : Type} {l : Filter ι} {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {U K : Set RealFourSpace} (h : EventuallyUnitaryLocally l g U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∀ᶠ n in l, ∀ x ∈ K, ∃ O, IsOpen O ∧ x ∈ O ∧ IsSmoothUnitaryOn (g n) O := by
  refine hK.induction_on (p := fun K => ∀ᶠ n in l, ∀ x ∈ K, ∃ O, IsOpen O ∧ x ∈ O ∧ IsSmoothUnitaryOn (g n) O)
    (Eventually.of_forall fun _ _ hx => hx.elim) (fun s t hst ht => ht.mono fun n hn x hx => hn x (hst hx))
    (fun s t hs ht => (hs.and ht).mono fun n hn x hx => hx.elim (hn.1 x) (hn.2 x)) fun x hx => ?_
  obtain ⟨ρ, hρ, hu⟩ := h x (hKU hx)
  exact ⟨ball x ρ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hρ),
    hu.mono fun n hn y hy => ⟨_, isOpen_ball, hy, hn⟩⟩
end

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem jetNormSq_one_le {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) {Γ : Connection W} {c : ℝ}
    (hc : ‖e.coframe x‖ ≤ c) (hΓ : ∀ i, ‖Γ x i‖ ≤ c) (f : RealFourSpace → W) :
    jetNormSq 1 f x ≤ (1 + 32 * c ^ 2 + 32 * c ^ 4) * (‖f x‖ ^ 2 + ‖covariantDeriv e Γ f x‖ ^ 2) := by
  have c0 : 0 ≤ c := (norm_nonneg _).trans hc
  have hd : ∀ i, ‖e.directionalDeriv i f x‖ ≤ ‖covariantDeriv e Γ f x‖ + c * ‖f x‖ := by
    intro i
    have h1 : e.directionalDeriv i f x = covariantDeriv e Γ f x i - Γ x i (f x) := by simp [covariantDeriv, covariantDerivAlong]
    rw [h1]
    refine (norm_sub_le _ _).trans (add_le_add (PiLp.norm_apply_le _ _) ?_)
    exact ((Γ x i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hΓ i) (norm_nonneg _))
  have hD : ‖fderiv ℝ f x‖ ≤ 4 * c * (‖covariantDeriv e Γ f x‖ + c * ‖f x‖) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h1 : fderiv ℝ f x v = ∑ i, e.coframe x v i • e.directionalDeriv i f x := by
      conv_lhs => rw [← he.frame_apply_coframe hx v, Frame.apply_eq_sum_basisVector]
      simp [Frame.directionalDeriv, map_sum]
    rw [h1]
    have h2 : ∀ i, ‖e.coframe x v i • e.directionalDeriv i f x‖ ≤ c * ‖v‖ * (‖covariantDeriv e Γ f x‖ + c * ‖f x‖) := by
      intro i
      rw [norm_smul]
      refine mul_le_mul ((PiLp.norm_apply_le _ _).trans (((e.coframe x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))) (hd i) (norm_nonneg _) (by positivity)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h2 i).trans (le_of_eq ?_))
    simp; ring
  have hj : jetNormSq 1 f x = ‖f x‖ ^ 2 + ‖fderiv ℝ f x‖ ^ 2 := by
    simp [jetNormSq, Finset.sum_range_succ, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one]
  rw [hj]
  have h3 := pow_le_pow_left₀ (norm_nonneg _) hD 2
  set a := ‖f x‖
  set b := ‖covariantDeriv e Γ f x‖
  have h4 : (4 * c * (b + c * a)) ^ 2 ≤ 32 * c ^ 2 * b ^ 2 + 32 * c ^ 4 * a ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg (b - c * a))]
  nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg a), mul_nonneg (pow_nonneg c0 4) (sq_nonneg b), sq_nonneg b]

theorem tendsto_zero_of_eventually_norm_le_mul {ι : Type} {l : Filter ι} {a : ι → ℝ} {D : ℝ}
    (h : ∀ δ > 0, ∀ᶠ n in l, ‖a n‖ ≤ δ * D) : Tendsto a l (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  have hp : 0 < |D| + 1 := by positivity
  refine (h (ε / (|D| + 1)) (by positivity)).mono fun n hn => hn.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ hp]
  nlinarith [le_abs_self D]

theorem tendsto_setIntegral_zero_of_eventually_le {ι : Type} {l : Filter ι} {K : Set RealFourSpace} (hK : IsCompact K) {h : ι → RealFourSpace → ℝ}
    (hh : ∀ δ > 0, ∀ᶠ n in l, ∀ x ∈ K, ‖h n x‖ ≤ δ) : Tendsto (fun n => ∫ x in K, h n x) l (𝓝 0) :=
  tendsto_zero_of_eventually_norm_le_mul (D := volume.real K) fun δ hδ => (hh δ hδ).mono fun _ hn =>
    norm_setIntegral_le_of_norm_le_const hK.measure_lt_top hn

theorem tendsto_setIntegral_inner_zero {ι : Type} {l : Filter ι} {K : Set RealFourSpace} (hK : IsCompact K) {f w : ι → RealFourSpace → W} {C : ℝ}
    (hf : ∀ᶠ n in l, ContinuousOn (f n) K ∧ ∫ x in K, ‖f n x‖ ^ 2 ≤ C)
    (hh : ∀ δ > 0, ∀ᶠ n in l, ∀ x ∈ K, ‖w n x‖ ≤ δ) :
    Tendsto (fun n => ∫ x in K, ⟪f n x, w n x⟫) l (𝓝 0) := by
  refine tendsto_zero_of_eventually_norm_le_mul (D := volume.real K + C) fun δ hδ => ((hh δ hδ).and hf).mono fun n hn => ?_
  obtain ⟨h1, h2, h3⟩ := hn
  have i1 : IntegrableOn (fun x => ‖f n x‖ ^ 2) K := (h2.norm.pow 2).integrableOn_compact hK
  have i0 : IntegrableOn (fun _ => (1 : ℝ)) K := continuousOn_const.integrableOn_compact hK
  refine (norm_integral_le_of_norm_le (g := fun x => δ * (1 + ‖f n x‖ ^ 2)) ((i0.add i1).const_mul δ)
    ?_).trans ?_
  · refine (ae_restrict_iff' hK.measurableSet).mpr (Eventually.of_forall fun x hx => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (h1 x hx) (norm_nonneg (f n x))
    nlinarith [mul_nonneg hδ.le (sq_nonneg (‖f n x‖ - 1)), mul_nonneg hδ.le (norm_nonneg (f n x))]
  · rw [integral_const_mul, integral_add i0 i1]
    refine mul_le_mul_of_nonneg_left (add_le_add (le_of_eq ?_) h3) hδ.le
    simp
end

end GaugeActionIntegralConvergence
end MonopoleEquations
