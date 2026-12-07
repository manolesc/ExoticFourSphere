import MonopoleEquations.BubblingCompactness.RemovableSingularityAndBubbling
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleLimitIntegrals

variable {r s : ℕ}

theorem structureCoeff_flat (i j k : Fin 4) (x : RealFourSpace) : Frame.flat.structureCoeff i j k x = 0 := by
  have hv : ∀ m, Frame.flat.basisVector m = fun _ => EuclideanSpace.single m 1 := fun m => by funext; rfl
  simp [Frame.structureCoeff, hv, VectorField.lieBracket]

theorem continuous_fieldStrength_flat_apply {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) (i j : Fin 4) :
    Continuous fun y => fieldStrength Frame.flat A y i j := by
  have comp : ∀ j, ContDiff ℝ ∞ (fun z => A z j) := fun j =>
    (piLpProj (InfinitesimalGaugeAlgebra r s) j).contDiff.comp hA
  have hd : ∀ i j, Continuous fun x => Frame.flat.directionalDeriv i (fun y => A y j) x := fun i j =>
    ((comp j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hbr : Continuous fun y => InfinitesimalGaugeAlgebra.bracket (A y i) (A y j) :=
    (InfinitesimalGaugeAlgebra.bracket.continuous.comp (comp i).continuous).clm_apply (comp j).continuous
  have : (fun y => fieldStrength Frame.flat A y i j) = fun x => Frame.flat.directionalDeriv i (fun y => A y j) x -
      Frame.flat.directionalDeriv j (fun y => A y i) x + InfinitesimalGaugeAlgebra.bracket (A x i) (A x j) := by
    funext x
    simp [fieldStrength, structureCoeff_flat]
  rw [this]
  exact ((hd i j).sub (hd j i)).add hbr

theorem continuous_fieldStrength_flat {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) : Continuous (fieldStrength Frame.flat A) := by
  have : Continuous fun y => (WithLp.toLp 2 fun i => WithLp.toLp 2 fun j =>
      fieldStrength Frame.flat A y i j : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => continuous_fieldStrength_flat_apply hA i j))
  exact this

theorem continuous_flatFieldStrengthNormSq {A : GaugePotential r s} (hA : ContDiff ℝ ∞ A) : Continuous (flatFieldStrengthNormSq A) := by
  unfold flatFieldStrengthNormSq
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_fieldStrength_flat_apply hA i j).norm.pow 2

theorem flatFieldStrengthNormSq_nonneg (A : GaugePotential r s) (y : RealFourSpace) : 0 ≤ flatFieldStrengthNormSq A y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem factorNormSq_nonneg (f : GaugeFactor r s) (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : 0 ≤ factorNormSq f w := by
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun α _ => ?_
  split_ifs
  · exact mul_self_nonneg _
  · exact le_rfl

theorem factorNormSq_le_norm_sq (f : GaugeFactor r s) (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : factorNormSq f w ≤ ‖w‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  split_ifs
  · exact (sq _).ge
  · exact sq_nonneg _

theorem eq_zero_of_forall_factorNormSq_eq_zero {w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)} (h : ∀ f, factorNormSq f w = 0) : w = 0 := by
  ext a α
  have h1 := h α.factor
  unfold factorNormSq factorInner at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg fun α _ => by
    split_ifs
    · exact mul_self_nonneg _
    · exact le_rfl)).1 h1 a (Finset.mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun α _ => by
    split_ifs
    · exact mul_self_nonneg _
    · exact le_rfl)).1 h2 α (Finset.mem_univ _)
  simpa using h3

theorem setIntegral_le_of_tendstoUniformlyOn {ι : Type} {l : Filter ι} [NeBot l] {Q : Set RealFourSpace} (hQ : IsCompact Q)
    {h : ι → RealFourSpace → ℝ} {u : RealFourSpace → ℝ} {E : ℝ} (hu : TendstoUniformlyOn h u l Q)
    (hc : ContinuousOn u Q) (hcn : ∀ᶠ n in l, ContinuousOn (h n) Q)
    (hE : ∀ᶠ n in l, (∫ y in Q, h n y) ≤ E) : (∫ y in Q, u y) ≤ E := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set c := volume.real Q with hcdef
  have hc0 : 0 ≤ c := measureReal_nonneg
  have hδ : 0 < ε / (c + 1) := by positivity
  obtain ⟨n, hn1, hn2, hn3⟩ :=
    (((Metric.tendstoUniformlyOn_iff.1 hu) _ hδ).and (hcn.and hE)).exists
  have hfin : volume Q ≠ ⊤ := hQ.measure_lt_top.ne
  have i1 : IntegrableOn u Q := hc.integrableOn_compact hQ
  have i2 : IntegrableOn (h n) Q := hn2.integrableOn_compact hQ
  have i3 : IntegrableOn (fun _ : RealFourSpace => ε / (c + 1)) Q := integrableOn_const hfin
  have hle : (∫ y in Q, u y) ≤ ∫ y in Q, (h n y + ε / (c + 1)) := by
    refine setIntegral_mono_on i1 (i2.add i3) hQ.measurableSet fun y hy => ?_
    have := hn1 y hy
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).1, (abs_lt.1 this).2]
  have hsum : (∫ y in Q, (h n y + ε / (c + 1))) = (∫ y in Q, h n y) + c * (ε / (c + 1)) := by
    rw [integral_add i2 i3, setIntegral_const]
    simp [hcdef]
  have hcε : c * (ε / (c + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

def puncturedExhaustion (S : Set RealFourSpace) (m : ℕ) : Set RealFourSpace :=
  closedBall 0 m \ ⋃ p ∈ S, ball p (1 / ((m : ℝ) + 1))

theorem isCompact_puncturedExhaustion (S : Set RealFourSpace) (m : ℕ) : IsCompact (puncturedExhaustion S m) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ (isBounded_closedBall.subset sdiff_subset)
  exact isClosed_closedBall.sdiff (isOpen_biUnion fun p _ => isOpen_ball)

theorem puncturedExhaustion_subset_compl (S : Set RealFourSpace) (m : ℕ) : puncturedExhaustion S m ⊆ Sᶜ := by
  intro y hy hyS
  refine hy.2 (mem_iUnion₂.2 ⟨y, hyS, mem_ball_self ?_⟩)
  positivity

theorem aecover_puncturedExhaustion {S : Set RealFourSpace} (hS : S.Finite) : AECover volume atTop (puncturedExhaustion S) where
  measurableSet m := (isCompact_puncturedExhaustion S m).measurableSet
  ae_eventually_mem := by
    have hnull : volume S = 0 := hS.measure_zero volume
    filter_upwards [compl_mem_ae_iff.2 hnull] with x hx
    have h1 : ∀ᶠ m : ℕ in atTop, ‖x‖ ≤ m := by
      filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with m hm
      exact (Nat.le_ceil _).trans (by exact_mod_cast hm)
    have h2 : ∀ᶠ m : ℕ in atTop, ∀ p ∈ S, 1 / ((m : ℝ) + 1) < dist x p := by
      refine (eventually_all_finite hS).2 fun p hp => ?_
      have hpos : 0 < dist x p := dist_pos.2 fun e => hx (e ▸ hp)
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hpos)
    filter_upwards [h1, h2] with m a b
    refine ⟨by simpa using a, fun hc => ?_⟩
    obtain ⟨p, hp, hb⟩ := mem_iUnion₂.1 hc
    exact absurd (mem_ball.1 hb) (not_lt.2 (b p hp).le)

theorem integrable_and_integral_le_of_forall_isCompact {S : Set RealFourSpace} (hS : S.Finite) {u : RealFourSpace → ℝ} {E : ℝ}
    (hnn : ∀ y, 0 ≤ u y) (hc : Continuous u)
    (hE : ∀ Q ⊆ Sᶜ, IsCompact Q → (∫ y in Q, u y) ≤ E) : Integrable u ∧ (∫ y, u y) ≤ E := by
  have hcov := aecover_puncturedExhaustion hS
  have hi : ∀ m, IntegrableOn u (puncturedExhaustion S m) := fun m =>
    hc.continuousOn.integrableOn_compact (isCompact_puncturedExhaustion S m)
  have hint : Integrable u := hcov.integrable_of_integral_bounded_of_nonneg_ae E hi
    (Eventually.of_forall hnn) (Eventually.of_forall fun m => hE _ (puncturedExhaustion_subset_compl S m) (isCompact_puncturedExhaustion S m))
  refine ⟨hint, le_of_tendsto (hcov.integral_tendsto_of_countably_generated hint)
    (Eventually.of_forall fun m => hE _ (puncturedExhaustion_subset_compl S m) (isCompact_puncturedExhaustion S m))⟩

end BubbleLimitIntegrals

open BubbleLimitIntegrals in
theorem bubbleLimitExists [Fact GaugeLimitOffFiniteSet] [Fact FiniteEnergyAntiSelfDualExtends] [Fact GaugeInvariantsConverge] [Fact TendstoSmoothLocallyProperties] :
    BubbleLimitExtendsAcrossInfinity := by
  intro r s V _ _ _ P τ hP ι l D S E hS hok he hjet hpj hfP hE
  have hU : univ \ S = Sᶜ := (compl_eq_univ_sdiff S).symm
  have hflat : Frame.flat.IsSmoothOn (univ : Set RealFourSpace) :=
    ⟨isOpen_univ, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩
  obtain ⟨g, A', Φ', hA', hΦ', hG⟩ := (Fact.out : GaugeLimitOffFiniteSet) r s V P τ hP ι l D univ S Frame.flat
    convex_univ hS hflat (by rwa [hU]) (by rwa [hU]) (by rwa [hU]) (by rwa [inter_univ])
  rw [hU] at hG
  have hA : ContDiff ℝ ∞ A' := contDiffOn_univ.1 hA'
  have hΦ : ContDiff ℝ ∞ Φ' := contDiffOn_univ.1 hΦ'
  obtain ⟨-, -, -, -, hjs, hfac, hsq, -⟩ := (Fact.out : GaugeInvariantsConverge) r s V P τ hP ι l D g _ hG
  have calc' := fun (f : ι → RealFourSpace → ℝ) (u : RealFourSpace → ℝ) (h : TendstoSmoothLocally (l : Filter ι) Sᶜ f u) =>
    ((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace ℝ Sᶜ f u).1 (l : Filter ι) h
  have hP0 : ∀ y ∉ S, selfDualFieldStrength Frame.flat A' y = 0 := by
    intro y hy
    refine eq_zero_of_forall_factorNormSq_eq_zero fun f => ?_
    have h1 := (calc' _ _ (hfac f).1).2.2.1 y hy
    have h2 : Tendsto (fun n => factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential y)) l (𝓝 0) := by
      have h3 : Tendsto (fun n => ‖selfDualFieldStrength (D n).frame (D n).potential y‖ ^ 2) l (𝓝 0) := by
        simpa using (hfP y hy).pow 2
      exact squeeze_zero (fun n => factorNormSq_nonneg f _) (fun n => factorNormSq_le_norm_sq f _) h3
    exact tendsto_nhds_unique h1 h2
  have hcP : Continuous (selfDualFieldStrength Frame.flat A') :=
    (selfDualComponents (InfinitesimalGaugeAlgebra r s)).continuous.comp (continuous_fieldStrength_flat hA)
  have hdense : Dense Sᶜ := hS.countable.dense_compl ℝ
  have hP1 : ∀ y, selfDualFieldStrength Frame.flat A' y = 0 := fun y =>
    congrFun (Continuous.ext_on hdense hcP continuous_const fun y hy => hP0 y hy) y
  have hQ : ∀ Q ⊆ Sᶜ, IsCompact Q → (∫ y in Q, flatFieldStrengthNormSq A' y) ≤ E := by
    intro Q hQS hQ
    obtain ⟨-, -, -, c1, -⟩ := calc' _ _ (hjs 0)
    obtain ⟨-, -, -, c2, -⟩ := calc' _ _ hsq
    obtain ⟨u1, s1⟩ := c1 Q hQS hQ
    obtain ⟨u2, s2⟩ := c2 Q hQS hQ
    have key : ∀ (D : LocalConfiguration r s V) (x : RealFourSpace),
        D.fieldStrengthNormSq x = D.jetNormSq P 0 x - iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) 1 D.spinor x := by
      intro D x
      simp [LocalConfiguration.jetNormSq, LocalConfiguration.fieldStrengthNormSq, iteratedCovariantDerivNormSq, iteratedCovariantDerivAlong]
    have hlim : TendstoUniformlyOn (fun n => (D n).fieldStrengthNormSq) (flatFieldStrengthNormSq A') (l : Filter ι) Q := by
      have e1 : (fun n => (D n).fieldStrengthNormSq) = fun n x => (D n).jetNormSq P 0 x -
          iteratedCovariantDerivNormSq (D n).frame (P.gaugeConnection (D n).potential) 1 (D n).spinor x := funext fun n => funext (key (D n))
      have e2 : flatFieldStrengthNormSq A' = fun x => LocalConfiguration.jetNormSq P ⟨Sᶜ, Frame.flat, A', Φ'⟩ 0 x -
          iteratedCovariantDerivNormSq Frame.flat (P.gaugeConnection A') 1 Φ' x := funext (key ⟨Sᶜ, Frame.flat, A', Φ'⟩)
      rw [e1, e2]
      exact u1.sub u2
    refine setIntegral_le_of_tendstoUniformlyOn hQ hlim (continuous_flatFieldStrengthNormSq hA).continuousOn ?_ (hE Q hQS hQ)
    filter_upwards [s1, s2] with n a1 a2
    obtain ⟨O1, -, h1, d1⟩ := a1
    obtain ⟨O2, -, h2, d2⟩ := a2
    have : (D n).fieldStrengthNormSq = fun x => (D n).jetNormSq P 0 x - iteratedCovariantDerivNormSq (D n).frame (P.gaugeConnection (D n).potential) 1 (D n).spinor x :=
      funext (key (D n))
    rw [this]
    exact (d1.continuousOn.mono h1).sub (d2.continuousOn.mono h2)
  obtain ⟨hint, hle⟩ := integrable_and_integral_le_of_forall_isCompact hS (flatFieldStrengthNormSq_nonneg A') (continuous_flatFieldStrengthNormSq hA) hQ
  obtain ⟨g₁, A₁, hcl, hA₁, heq⟩ := (Fact.out : FiniteEnergyAntiSelfDualExtends) r s A' hA hP1 hint
  exact ⟨g, A', A₁, Φ', g₁, hA, hΦ, hA₁, hcl, hG, hP1, heq, hle⟩

instance instFactBubbleLimitExists
    [Fact GaugeLimitOffFiniteSet] [Fact FiniteEnergyAntiSelfDualExtends] [Fact GaugeInvariantsConverge] [Fact TendstoSmoothLocallyProperties] :
    Fact BubbleLimitExtendsAcrossInfinity := ⟨bubbleLimitExists⟩

end MonopoleEquations
