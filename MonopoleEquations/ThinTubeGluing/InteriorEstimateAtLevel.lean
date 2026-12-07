import MonopoleEquations.ThinTubeGluing.InteriorRegularityResidual
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace InteriorRegularityInduction

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

def InteriorEstimateAtLevel (U : Set RealFourSpace) (e : Frame) (γ : Fin 4 → W →L[ℝ] W') (b : RealFourSpace → W →L[ℝ] W') (K K' : Set RealFourSpace)
    (k m : ℕ) : Prop :=
  ∃ θ > 0, ∃ C, 0 ≤ C ∧ ∀ (a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W') (b' : RealFourSpace → W →L[ℝ] W'),
    ContDiffOn ℝ ∞ a U → ContDiffOn ℝ ∞ b' U → (∀ x ∈ K', jetNormSq k a x ≤ θ ∧ jetNormSq k b' x ≤ 1) →
    ∀ f, ContDiffOn ℝ ∞ f U → integralJetNormSq K m f ≤ C * (integralJetNormSq K' k (residual e γ b a b' f) + integralJetNormSq K' 0 f)

set_option maxHeartbeats 1600000 in
theorem interiorEstimateAtLevel_self_succ_of_forall_self [Fact InteriorEllipticEstimate] [Fact LocalJetEstimates] {U : Set RealFourSpace} {e : Frame} {γ : Fin 4 → W →L[ℝ] W'}
    {b : RealFourSpace → W →L[ℝ] W'} (he : e.IsSmoothOn U) (hb : ContDiffOn ℝ ∞ b U) (hγ : SatisfiesAnticommutationRelations γ) (k : ℕ)
    {K K' : Set RealFourSpace} (N : CompactNesting K K' U) (low : ∀ K1, CompactNesting K1 K' U → InteriorEstimateAtLevel U e γ b K1 K' k k) :
    InteriorEstimateAtLevel U e γ b K K' k (k + 1) := by
  have hU := N.isOpen
  have hK'U := N.subset_open
  have hK' := N.isCompact_outer
  obtain ⟨K1, hK1, hKK1, hK1K'⟩ := exists_compact_between N.isCompact_inner isOpen_interior N.subset_interior
  have N1 : CompactNesting K1 K' U := ⟨hK1, N.isCompact_outer, hU, hK1K', N.subset_open⟩
  have h1' : K1 ⊆ K' := hK1K'.trans interior_subset
  have hK1U : K1 ⊆ U := h1'.trans N.subset_open
  obtain ⟨β, hβ, hβ1, hβ0⟩ := FirstOrderOperatorEstimate.exists_contDiff_eq_one_nhdsSet_eq_zero_off N.isCompact_inner hKK1
  have hβc := hK1.isClosed
  have hdβ0 : ∀ y ∉ K1, fderiv ℝ β y = 0 := fderiv_eq_zero_of_not_mem hβc hβ0
  obtain ⟨θ1, hθ1, C1, hC1, hlow⟩ := low K1 N1
  obtain ⟨C0, hC0⟩ := (Fact.out : InteriorEllipticEstimate) W W' K1 K' U k e γ b N1 he hb hγ
  have hJC := (Fact.out : LocalJetEstimates) W' W' W' K' U k hK' hU hK'U
  have hβW : ContDiffOn ℝ ∞ (fun y => β y • ContinuousLinearMap.id ℝ W) U :=
    hβ.contDiffOn.smul contDiffOn_const
  have hβW' : ContDiffOn ℝ ∞ (fun y => β y • ContinuousLinearMap.id ℝ W') U :=
    hβ.contDiffOn.smul contDiffOn_const
  obtain ⟨Mg, hMg, hMgb⟩ := exists_jetNormSq_clm_apply_le_mul hK' hU hK'U hβW k
  obtain ⟨Mh, hMh, hMhb⟩ := exists_jetNormSq_clm_apply_le_mul hK' hU hK'U hβW' k
  obtain ⟨Mγ, hMγ, hMγb⟩ := exists_jetNormSq_clm_apply_le_mul hK' hU hK'U (contDiffOn_commutatorScalarMul (γ := γ) he.contDiffOn hβ) k
  obtain ⟨Mβ, hMβ, hMβb⟩ := exists_jetNormSq_clm_apply_le_mul hK' hU hK'U (contDiff_negDifferentialTensor (W := W) hβ).contDiffOn k
  set Ck : ℝ := (k + 1) * ((2 : ℝ) ^ k) ^ 2 with hCk
  have hCk0 : 0 ≤ Ck := by positivity
  set C0' := max C0 0 with hC0'
  have hC0'0 : 0 ≤ C0' := le_max_right _ _
  set θ := min θ1 (min 1 (1 / (4 * C0' * Ck + 1))) with hθ
  have hθ0 : 0 < θ := lt_min hθ1 (lt_min one_pos (by positivity))
  have hθθ1 : θ ≤ θ1 := min_le_left _ _
  have hθ1' : θ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hθs : 4 * C0' * Ck * θ ≤ 1 := by
    have h : θ ≤ 1 / (4 * C0' * Ck + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have hpos : 0 < 4 * C0' * Ck + 1 := by positivity
    rw [le_div_iff₀ hpos] at h
    linarith [hθ0]
  set Q := 16 * (Mγ + Ck * Mβ + Ck * Mg) + Mg with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨θ, hθ0, 2 * C0' * (16 * Mh + Q * C1), by positivity, fun a b' ha hb' hj f hf => ?_⟩
  have hjθ : ∀ x ∈ K', jetNormSq k a x ≤ θ := fun x hx => (hj x hx).1
  set g : RealFourSpace → W := fun y => β y • f y with hg
  have hgs : ContDiffOn ℝ ∞ g U := hβ.contDiffOn.smul hf
  have hg0 : ∀ y ∉ K1, g y = 0 := fun y hy => by simp [g, hβ0 y hy]
  have hdg0 : ∀ y ∉ K1, fderiv ℝ g y = 0 := fderiv_eq_zero_of_not_mem hβc hg0
  set r := residual e γ b a b' f with hr
  have hrs : ContDiffOn ℝ ∞ r U := contDiffOn_residual hU he.contDiffOn hb ha hb' hf
  have hgeq : (fun y => (β y • ContinuousLinearMap.id ℝ W) (f y)) = g := by funext y; simp [g]
  have hgf : ∀ x ∈ K', jetNormSq k g x ≤ Mg * jetNormSq k f x := fun x hx => by
    have := hMgb f hf x hx
    rwa [hgeq] at this
  have e1 : integralJetNormSq K (k + 1) f ≤ integralJetNormSq K1 (k + 1) g := by
    have h := FirstOrderOperatorEstimate.integralJetNormSq_congr (k := k + 1) N.isCompact_inner (f := f) (g := g) fun x hx => by
      filter_upwards [hβ1.filter_mono (nhds_le_nhdsSet hx)] with y hy
      simp [g, hy]
    rw [h]
    exact FirstOrderOperatorEstimate.integralJetNormSq_mono_set hK1 (hKK1.trans interior_subset) (FirstOrderOperatorEstimate.integrableOn_jetNormSq_of_contDiffOn hK1 hU hK1U hgs _)
  have e2 : integralJetNormSq K1 (k + 1) g ≤
      C0' * (integralJetNormSq K' k (fun x => ∑ i, γ i (e.directionalDeriv i g x) + b x (g x)) + integralJetNormSq K' k g) :=
    FirstOrderOperatorEstimate.le_max_zero_mul_of_le_mul (hC0 g hgs)
      (add_nonneg (FirstOrderOperatorEstimate.integralJetNormSq_nonneg hK' _ _) (FirstOrderOperatorEstimate.integralJetNormSq_nonneg hK' _ _))
  have e3 : integralJetNormSq K' k g ≤ Mg * integralJetNormSq K1 k f :=
    integralJetNormSq_le_of_eq_zero_off hK1 hK' h1' hU hK1U hf (fun x hx => hgf x (h1' hx))
      (fun x _ hx => jetNormSq_eq_zero_of_not_mem hβc hg0 k x hx)
  set A : RealFourSpace → W' := fun y => a y (fderiv ℝ g y) with hA
  set P1 : RealFourSpace → W' := fun y => β y • r y with hP1
  set Pcomm : RealFourSpace → W' := fun y => commutatorScalarMul e γ β y (f y) with hPcomm
  set P3 : RealFourSpace → W' := fun y => a y (negDifferentialTensor W β y (f y)) with hP3
  set P4 : RealFourSpace → W' := fun y => b' y (g y) with hP4
  have hAs : ContDiffOn ℝ ∞ A U := ha.clm_apply (JetNormCalculus.contDiffOn_fderiv_of_isOpen hU hgs)
  have hP1s : ContDiffOn ℝ ∞ P1 U := hβ.contDiffOn.smul hrs
  have hP2s : ContDiffOn ℝ ∞ Pcomm U := (contDiffOn_commutatorScalarMul he.contDiffOn hβ).clm_apply hf
  have hLf : ContDiffOn ℝ ∞ (fun y => negDifferentialTensor W β y (f y)) U := (contDiff_negDifferentialTensor hβ).contDiffOn.clm_apply hf
  have hP3s : ContDiffOn ℝ ∞ P3 U := ha.clm_apply hLf
  have hP4s : ContDiffOn ℝ ∞ P4 U := hb'.clm_apply hgs
  have hD : integralJetNormSq K' k (fun x => ∑ i, γ i (e.directionalDeriv i g x) + b x (g x)) =
      integralJetNormSq K' k (A + (P1 + Pcomm + P3 + P4)) :=
    FirstOrderOperatorEstimate.integralJetNormSq_congr hK' fun x hx =>
      Filter.eventually_of_mem (hU.mem_nhds (hK'U hx)) fun y hy => sum_directionalDeriv_smul_add_eq hU hβ hf a b' hy
  have s0 : integralJetNormSq K' k (A + (P1 + Pcomm + P3 + P4)) ≤ 2 * integralJetNormSq K' k A + 2 * integralJetNormSq K' k (P1 + Pcomm + P3 + P4) :=
    (hJC.2.2.2.2 A _ hAs (((hP1s.add hP2s).add hP3s).add hP4s)).2.2.1
  have s4 : integralJetNormSq K' k (P1 + Pcomm + P3 + P4) ≤ 2 * integralJetNormSq K' k (P1 + Pcomm + P3) + 2 * integralJetNormSq K' k P4 :=
    (hJC.2.2.2.2 _ P4 ((hP1s.add hP2s).add hP3s) hP4s).2.2.1
  have s5 : integralJetNormSq K' k (P1 + Pcomm + P3) ≤ 2 * integralJetNormSq K' k (P1 + Pcomm) + 2 * integralJetNormSq K' k P3 :=
    (hJC.2.2.2.2 _ P3 (hP1s.add hP2s) hP3s).2.2.1
  have hjet_add : integralJetNormSq K' k (P1 + Pcomm) ≤ 2 * integralJetNormSq K' k P1 + 2 * integralJetNormSq K' k Pcomm :=
    (hJC.2.2.2.2 P1 Pcomm hP1s hP2s).2.2.1
  have b1 : integralJetNormSq K' k P1 ≤ Mh * integralJetNormSq K' k r := by
    refine integralJetNormSq_le_of_eq_zero_off hK' hK' subset_rfl hU hK'U hrs (fun x hx => ?_) (fun x hx hx' => absurd hx hx')
    have := hMhb r hrs x hx
    rwa [show (fun y => (β y • ContinuousLinearMap.id ℝ W') (r y)) = P1 by funext y; simp [P1]] at this
  have b2 : integralJetNormSq K' k Pcomm ≤ Mγ * integralJetNormSq K1 k f :=
    integralJetNormSq_le_of_eq_zero_off hK1 hK' h1' hU hK1U hf (fun x hx => hMγb f hf x (h1' hx))
      (fun x _ hx => jetNormSq_eq_zero_of_not_mem hβc (fun y hy => by simp [Pcomm, commutatorScalarMul, hdβ0 y hy]) k x hx)
  have b3 : integralJetNormSq K' k P3 ≤ (Ck * θ * Mβ) * integralJetNormSq K1 k f := by
    refine integralJetNormSq_le_of_eq_zero_off hK1 hK' h1' hU hK1U hf (fun x hx => ?_)
      (fun x _ hx => jetNormSq_eq_zero_of_not_mem hβc (fun y hy => by simp [P3, negDifferentialTensor, hdβ0 y hy]) k x hx)
    have h1 := jetNormSq_clm_apply_le hU (hK1U hx) ha hLf k
    have h2 : jetNormSq k a x * jetNormSq k (fun y => negDifferentialTensor W β y (f y)) x ≤ θ * (Mβ * jetNormSq k f x) :=
      mul_le_mul (hjθ x (h1' hx)) (hMβb f hf x (h1' hx)) (JetNormCalculus.jetNormSq_nonneg _ _ _) hθ0.le
    calc jetNormSq k P3 x ≤ Ck * (jetNormSq k a x * jetNormSq k (fun y => negDifferentialTensor W β y (f y)) x) := h1
      _ ≤ Ck * (θ * (Mβ * jetNormSq k f x)) := mul_le_mul_of_nonneg_left h2 hCk0
      _ = Ck * θ * Mβ * jetNormSq k f x := by ring
  have b4 : integralJetNormSq K' k P4 ≤ (Ck * Mg) * integralJetNormSq K1 k f := by
    refine integralJetNormSq_le_of_eq_zero_off hK1 hK' h1' hU hK1U hf (fun x hx => ?_)
      (fun x _ hx => jetNormSq_eq_zero_of_not_mem hβc (fun y hy => by simp [P4, hg0 y hy]) k x hx)
    have h1 := jetNormSq_clm_apply_le hU (hK1U hx) hb' hgs k
    have h2 : jetNormSq k b' x * jetNormSq k g x ≤ 1 * (Mg * jetNormSq k f x) :=
      mul_le_mul (hj x (h1' hx)).2 (hgf x (h1' hx)) (JetNormCalculus.jetNormSq_nonneg _ _ _) zero_le_one
    calc jetNormSq k P4 x ≤ Ck * (jetNormSq k b' x * jetNormSq k g x) := h1
      _ ≤ Ck * (1 * (Mg * jetNormSq k f x)) := mul_le_mul_of_nonneg_left h2 hCk0
      _ = Ck * Mg * jetNormSq k f x := by ring
  have bA : integralJetNormSq K' k A ≤ (Ck * θ) * integralJetNormSq K1 (k + 1) g := by
    refine integralJetNormSq_le_of_eq_zero_off hK1 hK' h1' hU hK1U hgs (fun x hx => ?_)
      (fun x _ hx => jetNormSq_eq_zero_of_not_mem hβc (fun y hy => by simp [A, hdg0 y hy]) k x hx)
    have h1 := jetNormSq_clm_apply_le hU (hK1U hx) ha (JetNormCalculus.contDiffOn_fderiv_of_isOpen hU hgs) k
    have h3 : jetNormSq k (fderiv ℝ g) x ≤ jetNormSq (k + 1) g x := by
      rw [FirstOrderOperatorEstimate.jetNormSq_succ]; nlinarith [sq_nonneg ‖g x‖]
    have h2 : jetNormSq k a x * jetNormSq k (fderiv ℝ g) x ≤ θ * jetNormSq (k + 1) g x :=
      mul_le_mul (hjθ x (h1' hx)) h3 (JetNormCalculus.jetNormSq_nonneg _ _ _) hθ0.le
    calc jetNormSq k A x ≤ Ck * (jetNormSq k a x * jetNormSq k (fderiv ℝ g) x) := h1
      _ ≤ Ck * (θ * jetNormSq (k + 1) g x) := mul_le_mul_of_nonneg_left h2 hCk0
      _ = Ck * θ * jetNormSq (k + 1) g x := by ring
  have hF1 := hlow a b' ha hb' (fun x hx => ⟨(hj x hx).1.trans hθθ1, (hj x hx).2⟩) f hf
  have hX0 := FirstOrderOperatorEstimate.integralJetNormSq_nonneg hK1 (k + 1) g
  have hF10 := FirstOrderOperatorEstimate.integralJetNormSq_nonneg hK1 k f
  have hY0 := FirstOrderOperatorEstimate.integralJetNormSq_nonneg hK' k r
  have hF00 := FirstOrderOperatorEstimate.integralJetNormSq_nonneg hK' 0 f
  have hp1 := FirstOrderOperatorEstimate.integralJetNormSq_nonneg hK' k P1
  have hp2 := FirstOrderOperatorEstimate.integralJetNormSq_nonneg hK' k Pcomm
  have hp3 := FirstOrderOperatorEstimate.integralJetNormSq_nonneg hK' k P3
  have hp4 := FirstOrderOperatorEstimate.integralJetNormSq_nonneg hK' k P4
  have p3' : Ck * θ * Mβ * integralJetNormSq K1 k f ≤ Ck * Mβ * integralJetNormSq K1 k f :=
    mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hθ1' (mul_nonneg hCk0 hMβ)]) hF10
  have hR : 2 * integralJetNormSq K' k (P1 + Pcomm + P3 + P4) + Mg * integralJetNormSq K1 k f ≤
      16 * Mh * integralJetNormSq K' k r + Q * integralJetNormSq K1 k f := by
    rw [hQ]; linarith
  have s1 : integralJetNormSq K1 (k + 1) g ≤ C0' * (2 * (Ck * θ * integralJetNormSq K1 (k + 1) g) +
      (2 * integralJetNormSq K' k (P1 + Pcomm + P3 + P4) + Mg * integralJetNormSq K1 k f)) := by
    refine e2.trans (mul_le_mul_of_nonneg_left ?_ hC0'0)
    rw [hD]; linarith
  have s2 : C0' * (2 * (Ck * θ * integralJetNormSq K1 (k + 1) g)) ≤ integralJetNormSq K1 (k + 1) g / 2 := by
    linarith [mul_le_mul_of_nonneg_right hθs hX0]
  have s3 := mul_le_mul_of_nonneg_left hR hC0'0
  have t3 : 16 * Mh * integralJetNormSq K' k r + Q * integralJetNormSq K1 k f ≤ (16 * Mh + Q * C1) * (integralJetNormSq K' k r + integralJetNormSq K' 0 f) := by
    linarith [mul_le_mul_of_nonneg_left hF1 hQ0, mul_nonneg hMh hF00]
  have hmul_le := mul_le_mul_of_nonneg_left t3 (by positivity : (0 : ℝ) ≤ 2 * C0')
  calc integralJetNormSq K (k + 1) f ≤ integralJetNormSq K1 (k + 1) g := e1
    _ ≤ 2 * C0' * (16 * Mh * integralJetNormSq K' k r + Q * integralJetNormSq K1 k f) := by linarith
    _ ≤ 2 * C0' * ((16 * Mh + Q * C1) * (integralJetNormSq K' k r + integralJetNormSq K' 0 f)) := hmul_le
    _ = 2 * C0' * (16 * Mh + Q * C1) * (integralJetNormSq K' k (residual e γ b a b' f) + integralJetNormSq K' 0 f) := by ring

end InteriorRegularityInduction
end MonopoleEquations
