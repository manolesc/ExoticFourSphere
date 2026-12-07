import MonopoleEquations.BubblingCompactness.LocalConfigurationEnergy
import MonopoleEquations.BubblingCompactness.SmoothExtensionAcrossRay
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PuncturedBallJetExtension

def axisBasePoint (R : ℝ) : RealFourSpace := (R / 8) • EuclideanSpace.single 0 1

theorem norm_axisBasePoint {R : ℝ} (hR : 0 < R) : ‖axisBasePoint R‖ = R / 8 := by
  rw [axisBasePoint, norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_eq_abs,
    abs_of_pos (by positivity)]

theorem zero_mem_negRay (q : RealFourSpace) : (0 : RealFourSpace) ∈ negRay q := ⟨0, le_rfl, by simp⟩

theorem self_not_mem_negRay {q : RealFourSpace} (hq : q ≠ 0) : q ∉ negRay q := by
  rintro ⟨s, hs, h⟩
  have h2 : (1 + s) • q = 0 := by
    rw [add_smul, one_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  rcases smul_eq_zero.1 h2 with h3 | h3
  · linarith
  · exact hq h3

theorem starConvex_ball_diff_negRay {q : RealFourSpace} (hq : q ≠ 0) {ρ : ℝ} (hqρ : q ∈ ball (0 : RealFourSpace) ρ) :
    StarConvex ℝ q (ball (0 : RealFourSpace) ρ \ negRay q) := by
  intro y hy a b ha hb hab
  refine ⟨(convex_ball (0 : RealFourSpace) ρ) hqρ hy.1 ha hb hab, ?_⟩
  rintro ⟨t, ht, h⟩
  rcases hb.eq_or_lt with hb0 | hb0
  · subst hb0
    have : a = 1 := by linarith
    subst this
    simp only [one_smul, zero_smul, add_zero] at h
    exact self_not_mem_negRay hq ⟨t, ht, h⟩
  · apply hy.2
    refine ⟨(t + a) / b, div_nonneg (by linarith) hb0.le, ?_⟩
    have h2 : b • y = -((t + a) • q) := by
      rw [add_smul, neg_add, ← h]; abel
    have h3 : y = b⁻¹ • (b • y) := by rw [smul_smul, inv_mul_cancel₀ hb0.ne', one_smul]
    rw [h3, h2, smul_neg, smul_smul, div_eq_inv_mul]

theorem nhdsWithin_diff_negRay_nontrivial (q : RealFourSpace) {U : Set RealFourSpace} (hU : IsOpen U) {x : RealFourSpace} (hx : x ∈ U) :
    (𝓝[U \ negRay q] x).NeBot := by
  have := ExtensionAcrossLine.nhdsWithin_compl_nontrivial_of_subset_lineThrough q (ExtensionAcrossLine.negRay_subset_lineThrough q) x
  rw [diff_eq, nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx))]
  exact this

theorem eqOn_of_eqOn_diff_negRay {W : Type} [TopologicalSpace W] [T2Space W] (q : RealFourSpace) {U : Set RealFourSpace}
    (hU : IsOpen U) {F G : RealFourSpace → W} (hF : ContinuousOn F U) (hG : ContinuousOn G U)
    (h : EqOn F G (U \ negRay q)) : EqOn F G U := by
  intro x hx
  haveI := nhdsWithin_diff_negRay_nontrivial q hU hx
  have h1 : Tendsto F (𝓝[U \ negRay q] x) (𝓝 (F x)) :=
    (hF.continuousAt (hU.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto G (𝓝[U \ negRay q] x) (𝓝 (G x)) :=
    (hG.continuousAt (hU.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (Tendsto.congr' (eventually_nhdsWithin_of_forall h) h1) h2

theorem forall_mem_of_forall_mem_diff_negRay {W : Type} [TopologicalSpace W] (q : RealFourSpace) {U : Set RealFourSpace} (hU : IsOpen U)
    {C : Set W} (hC : IsClosed C) {F : RealFourSpace → W} (hF : ContinuousOn F U)
    (h : ∀ x ∈ U \ negRay q, F x ∈ C) : ∀ x ∈ U, F x ∈ C := by
  intro x hx
  haveI := nhdsWithin_diff_negRay_nontrivial q hU hx
  exact hC.mem_of_tendsto
    ((hF.continuousAt (hU.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall h)

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem gaugeTransform_apply_congr (e : Frame) {g g' : RealFourSpace → GaugeAmbientAlgebra r s} (A : GaugePotential r s) {x : RealFourSpace}
    (h : g =ᶠ[𝓝 x] g') : gaugeTransform e g A x = gaugeTransform e g' A x := by
  simp only [gaugeTransform, Frame.directionalDeriv, h.fderiv_eq, h.eq_of_nhds]

theorem isSmoothOn_mono {e : Frame} {U S : Set RealFourSpace} (he : e.IsSmoothOn U) (hS : IsOpen S)
    (hSU : S ⊆ U) : e.IsSmoothOn S :=
  ⟨hS, he.contDiffOn.mono hSU, fun x hx => he.isInvertible x (hSU hx)⟩

theorem exists_frameBoundedOn_of_isCompact {e : Frame} {O K : Set RealFourSpace} (hO : IsOpen O) (he : e.IsSmoothOn O)
    (hK : IsCompact K) (hKO : K ⊆ O) (k : ℕ) : ∃ C, FrameBoundedOn e K k C := by
  have hcont : ContinuousOn (fun x => ‖(e x).inverse‖ +
      ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j e x‖) O := by
    refine ContinuousOn.add ?_ ?_
    · refine ContinuousOn.norm ?_
      intro x hx
      obtain ⟨E, hE⟩ := he.isInvertible x hx
      have h0 := (contDiffAt_map_inverse (n := 0) E).continuousAt
      rw [hE] at h0
      exact (h0.comp (he.contDiffOn.continuousOn.continuousAt (hO.mem_nhds hx))).continuousWithinAt
    · refine continuousOn_finset_sum _ fun j _ => ?_
      exact ((he.contDiffOn.continuousOn_iteratedFDerivWithin (m := j) (WithTop.coe_le_coe.2 le_top) hO.uniqueDiffOn).congr
        fun x hx => (iteratedFDerivWithin_of_isOpen j hO hx).symm).norm
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hcont.mono hKO)
  refine ⟨C, fun x hx => ?_⟩
  have h := hC x hx
  rw [Real.norm_eq_abs] at h
  have h' := (le_abs_self _).trans h
  have hs : 0 ≤ ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j e x‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hn : 0 ≤ ‖(e x).inverse‖ := norm_nonneg _
  refine ⟨(by linarith : ‖(e x).inverse‖ ≤ C), fun j hj => ?_⟩
  have h1 := Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j e x‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  linarith

theorem uniformlyBoundedFrames_const_of_subset_isCompact {e : Frame} {O K S : Set RealFourSpace} (hO : IsOpen O) (he : e.IsSmoothOn O)
    (hK : IsCompact K) (hKO : K ⊆ O) (hS : IsOpen S) (hSK : S ⊆ K) :
    UniformlyBoundedFrames ⊤ (fun _ : Unit => S) (fun _ => e) := by
  intro k
  obtain ⟨C, hC⟩ := exists_frameBoundedOn_of_isCompact hO he hK hKO k
  exact ⟨C, eventually_top.2 fun _ => ⟨isSmoothOn_mono he hS (hSK.trans hKO),
    fun x hx => hC x (hSK hx)⟩⟩

theorem iteratedCovariantDerivNormSq_nonneg {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (Γ : Connection W) (k : ℕ) (u : RealFourSpace → W) (x : RealFourSpace) : 0 ≤ iteratedCovariantDerivNormSq e Γ k u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_norm_iteratedCovariantDerivAlong_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame)
    (Γ : Connection W) (L : List (Fin 4)) (u : RealFourSpace → W) (x : RealFourSpace) :
    ‖iteratedCovariantDerivAlong e Γ L u x‖ ^ 2 ≤ iteratedCovariantDerivNormSq e Γ L.length u x := by
  unfold iteratedCovariantDerivNormSq
  have := Finset.single_le_sum
    (f := fun I : Fin L.length → Fin 4 => ‖iteratedCovariantDerivAlong e Γ (List.ofFn I) u x‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ L.get)
  simpa [List.ofFn_get] using this

theorem iteratedCovariantDerivNormSq_fieldStrength_le_jetNormSq (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (i j : Fin 4) (k : ℕ) (x : RealFourSpace) :
    iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j) x ≤ D.jetNormSq P k x := by
  unfold LocalConfiguration.jetNormSq
  have h1 := Finset.single_le_sum (f := fun j => iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j) x)
    (fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ j)
  have h2 := Finset.single_le_sum (f := fun i => ∑ j, iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j) x)
    (fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _) (Finset.mem_univ i)
  have h3 := iteratedCovariantDerivNormSq_nonneg D.frame (P.gaugeConnection D.potential) (k + 1) D.spinor x
  linarith

theorem iteratedCovariantDerivNormSq_spinor_le_jetNormSq (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (k : ℕ) (x : RealFourSpace) :
    iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) (k + 1) D.spinor x ≤ D.jetNormSq P k x := by
  unfold LocalConfiguration.jetNormSq
  have h2 : 0 ≤ ∑ i, ∑ j, iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j) x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => iteratedCovariantDerivNormSq_nonneg _ _ _ _ _
  linarith

theorem exists_fieldJetBound_of_onPuncturedBall [Fact PuncturedJetBounded] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ)
    (hP : P.IsQuaternionicUnitary) (D : LocalConfiguration r s V) (R : ℝ) (hD : D.OnPuncturedBall P τ R) :
    ∀ d, ∃ t, ∀ x ∈ ball (0 : RealFourSpace) (R / 2) \ {0}, D.FieldJetBound P d x t := by
  intro d
  obtain ⟨κ, hκ⟩ := hD.exists_backgroundJetBoundOn 0
  have hM := fun k => (Fact.out : PuncturedJetBounded) r s V P τ hP D R hD k
  choose M hM using hM
  set B := 1 + |κ| + ∑ k ∈ Finset.range (d + 1), √|M k| with hBdef
  have hS : 0 ≤ ∑ k ∈ Finset.range (d + 1), √|M k| :=
    Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _
  have hB1 : 1 ≤ B := by have := abs_nonneg κ; linarith
  have key : ∀ x ∈ ball (0 : RealFourSpace) (R / 2) \ {0}, ∀ k ≤ d, ∀ c : ℝ, 0 ≤ c →
      c ^ 2 ≤ D.jetNormSq P k x → c ≤ B := by
    intro x hx k hk c hc hc2
    have h1 : c ≤ √|M k| := by
      rw [← Real.sqrt_sq hc]
      exact Real.sqrt_le_sqrt (hc2.trans ((hM k x hx).trans (le_abs_self _)))
    have h2 : √|M k| ≤ ∑ k ∈ Finset.range (d + 1), √|M k| :=
      Finset.single_le_sum (f := fun k => √|M k|) (fun _ _ => Real.sqrt_nonneg _)
        (Finset.mem_range.2 (by omega))
    have := abs_nonneg κ
    linarith
  have pw : ∀ m, 1 ≤ m → B ≤ B ^ m := fun m hm => le_self_pow₀ hB1 (by omega)
  refine ⟨B, fun x hx => ⟨fun i j I hI => ?_, fun I hI => ?_⟩⟩
  · exact (key x hx I.length (by omega) _ (norm_nonneg _)
      ((sq_norm_iteratedCovariantDerivAlong_le _ _ I _ x).trans (iteratedCovariantDerivNormSq_fieldStrength_le_jetNormSq P D i j _ x))).trans (pw _ (by omega))
  · cases I with
    | nil =>
      have hx' : x ∈ ball (0 : RealFourSpace) R \ {0} :=
        ⟨ball_subset_ball (by linarith [hD.radius_pos]) hx.1, hx.2⟩
      have := (hκ x hx').2
      have := abs_nonneg κ
      simp only [iteratedCovariantDerivAlong, List.length_nil, zero_add, pow_one]
      linarith [le_abs_self κ]
    | cons a I =>
      simp only [List.length_cons] at hI ⊢
      exact (key x hx I.length (by omega) _ (norm_nonneg _)
        ((sq_norm_iteratedCovariantDerivAlong_le _ _ (a :: I) _ x).trans (iteratedCovariantDerivNormSq_spinor_le_jetNormSq P D _ x))).trans (pw _ (by omega))

end PuncturedBallJetExtension
end MonopoleEquations
