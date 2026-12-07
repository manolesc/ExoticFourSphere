import MonopoleEquations.ExponentialDecay.ExteriorUnitaryGaugeDecay
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
open QuaternionStarNorm
namespace WeightedDerivativeDecay

theorem fieldSpace_ext {u v : FieldSpace} (h1 : ∀ i, u.fst i = v.fst i) (h2 : u.snd = v.snd) : u = v :=
  WithLp.ofLp_injective _ (Prod.ext (PiLp.ext h1) h2)

theorem isSmoothPositiveOn_mono {m : WarpedMetric} {U V : Set ℂ} (h : m.IsSmoothPositiveOn U) (hV : IsOpen V) (hVU : V ⊆ U) : m.IsSmoothPositiveOn V :=
  ⟨hV, h.contDiffOn_logConformalFactor.mono hVU, h.contDiffOn_firstFiberWarp.mono hVU, h.contDiffOn_secondFiberWarp.mono hVU, fun z hz => h.fiberWarps_pos z (hVU hz)⟩

theorem isOpen_openExterior (R : ℝ) : IsOpen (openExterior R) := isOpen_lt continuous_const continuous_norm

theorem isOpen_leftHalfPlane (s : ℝ) : IsOpen (leftHalfPlane s) := isOpen_lt Complex.continuous_re continuous_const

theorem gaugeAction_congr [Fact GaugeActionCoordFormulas] {m m' : WarpedMetric} {U : Set ℂ} (hm : m.IsSmoothPositiveOn U) (hm' : m'.IsSmoothPositiveOn U)
    {g g' : ℂ → GaugeAmbientAlgebra 2 2} (hg : IsSmoothUnitaryGauge U g) (hg' : IsSmoothUnitaryGauge U g') {c c' : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c U)
    (hc' : ContDiffOn ℝ ∞ c' U) {z : ℂ} (hz : z ∈ U) (hσ : m.logConformalFactor z = m'.logConformalFactor z) (hgg : g =ᶠ[𝓝 z] g')
    (hcc : c z = c' z) : planarGaugeAction m g c z = planarGaugeAction m' g' c' z := by
  obtain ⟨-, -, -, hG⟩ := (Fact.out : GaugeActionCoordFormulas) m U hm g hg c hc
  obtain ⟨-, -, -, hG'⟩ := (Fact.out : GaugeActionCoordFormulas) m' U hm' g' hg' c' hc'
  obtain ⟨hAt, hAh, ha1, ha3, hph, -⟩ := hG z hz
  obtain ⟨hAt', hAh', ha1', ha3', hph', -⟩ := hG' z hz
  have hg0 : g z = g' z := hgg.self_of_nhds
  have hd : fderiv ℝ g z = fderiv ℝ g' z := hgg.fderiv_eq
  have hdt : derivAlongReal g z = derivAlongReal g' z := by simp only [derivAlongReal, hd]
  have hdh : derivAlongImag g z = derivAlongImag g' z := by simp only [derivAlongImag, hd]
  have hE : Real.exp (m'.logConformalFactor z) ≠ 0 := (Real.exp_pos _).ne'
  have eAt : potentialRe m c z = potentialRe m' c' z := by simp only [potentialRe, hσ, hcc]
  have eAh : potentialIm m c z = potentialIm m' c' z := by simp only [potentialIm, hσ, hcc]
  have h0 : (planarGaugeAction m g c z).fst 0 = (planarGaugeAction m' g' c' z).fst 0 := by
    have h := hAt.trans (by rw [eAt, hg0, hdt]) |>.trans hAt'.symm
    simp only [potentialRe, hσ] at h
    exact smul_right_injective _ hE h
  have h2 : (planarGaugeAction m g c z).fst 2 = (planarGaugeAction m' g' c' z).fst 2 := by
    have h := hAh.trans (by rw [eAh, hg0, hdh]) |>.trans hAh'.symm
    simp only [potentialIm, hσ] at h
    exact smul_right_injective _ hE h
  have h1 : (planarGaugeAction m g c z).fst 1 = (planarGaugeAction m' g' c' z).fst 1 := by
    show firstFiberPotential (planarGaugeAction m g c) z = firstFiberPotential (planarGaugeAction m' g' c') z
    rw [ha1, ha1', hg0]; simp only [firstFiberPotential, hcc]
  have h3 : (planarGaugeAction m g c z).fst 3 = (planarGaugeAction m' g' c' z).fst 3 := by
    show secondFiberPotential (planarGaugeAction m g c) z = secondFiberPotential (planarGaugeAction m' g' c') z
    rw [ha3, ha3', hg0]; simp only [secondFiberPotential, hcc]
  have h4 : (planarGaugeAction m g c z).snd = (planarGaugeAction m' g' c' z).snd := by
    show spinorField (planarGaugeAction m g c) z = spinorField (planarGaugeAction m' g' c') z
    rw [hph, hph', hg0]; simp only [spinorField, hcc]
  refine fieldSpace_ext (fun i => ?_) h4
  fin_cases i
  exacts [h0, h1, h2, h3]

theorem iteratedFDerivBoundedOn_congr_of_eventuallyEq {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f g : ℂ → A} {z : ℂ} {j : ℕ} {K : ℝ}
    (h : f =ᶠ[𝓝 z] g) (hf : IteratedFDerivBoundedOn j K f {z}) : IteratedFDerivBoundedOn j K g {z} := by
  intro i _ x hx
  rw [Set.mem_singleton_iff.1 hx, ← (h.iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds]
  exact hf i (by assumption) z rfl

theorem iteratedFDerivBoundedOn_clm_comp {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : A →L[ℝ] B) {f : ℂ → A} {z : ℂ} {j : ℕ} {K : ℝ} (hf : ContDiffAt ℝ ∞ f z) (h : IteratedFDerivBoundedOn j K f {z}) :
    IteratedFDerivBoundedOn j (‖L‖ * K) (L ∘ f) {z} := by
  intro i hi x hx
  rw [Set.mem_singleton_iff.1 hx]
  refine (L.norm_iteratedFDeriv_comp_left hf (by exact_mod_cast le_top)).trans ?_
  exact mul_le_mul_of_nonneg_left (h i hi z rfl) (norm_nonneg _)

theorem iteratedFDerivBoundedOn_mono {X A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : X → A} {S T : Set X} {j j' : ℕ} {K K' : ℝ} (h : IteratedFDerivBoundedOn j K f S) (hK : K ≤ K') (hj : j' ≤ j) (hST : T ⊆ S) :
    IteratedFDerivBoundedOn j' K' f T := fun i hi x hx => (h i (hi.trans hj) x (hST hx)).trans hK

theorem expBoundedOnLeftHalfPlane_mono {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {a s : ℝ} {C C' : ℕ → ℝ} {f : ℂ → A}
    (h : ExpBoundedOnLeftHalfPlane a s C f) (hC : ∀ j, C j ≤ C' j) : ExpBoundedOnLeftHalfPlane a s C' f := fun j w hw =>
  (h j w hw).trans (mul_le_mul_of_nonneg_right (hC j) (Real.exp_pos _).le)

theorem expWeightedDerivL2BoundOutsideBall_mono {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {R d : ℝ} {j : ℕ} {C C' : ℝ} {f : ℂ → A}
    (h : ExpWeightedDerivL2BoundOutsideBall R d j C f) (hC : C ≤ C') : ExpWeightedDerivL2BoundOutsideBall R d j C' f := ⟨h.1, h.2.trans hC⟩

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem continuousOn_iteratedFDerivNorm {f : ℂ → A} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) :
    ContinuousOn (fun z => iteratedFDerivNorm j f z) U := by
  have h := hf.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top) hU.uniqueDiffOn
  exact (h.congr (fun x hx => (iteratedFDerivWithin_of_isOpen j hU hx).symm)).norm

theorem coshWeight_pos (z : ℂ) : 0 < coshWeight z := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)

theorem continuous_coshWeight : Continuous coshWeight :=
  (Real.continuous_cosh.comp Complex.continuous_re).mul (Real.continuous_cosh.comp Complex.continuous_im)

theorem continuousOn_weightedIntegrand {f : ℂ → A} {R₁ : ℝ} (hf : ContDiffOn ℝ ∞ f (openExterior R₁)) (d : ℝ) (j : ℕ) :
    ContinuousOn (fun z => coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j f z ^ 2) (openExterior R₁) :=
  ((continuous_coshWeight.mul (Real.continuous_exp.comp (continuous_const.mul continuous_norm))).continuousOn).mul
    ((continuousOn_iteratedFDerivNorm (isOpen_openExterior R₁) hf j).pow 2)

theorem measurableSet_le_norm (a : ℝ) : MeasurableSet {z : ℂ | a ≤ ‖z‖} :=
  (isClosed_le continuous_const continuous_norm).measurableSet

theorem aestronglyMeasurable_weightedIntegrand {f : ℂ → A} {R₁ a : ℝ} (hf : ContDiffOn ℝ ∞ f (openExterior R₁)) (h : R₁ < a) (d : ℝ) (j : ℕ) :
    AEStronglyMeasurable (fun z => coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j f z ^ 2)
      (volume.restrict {z : ℂ | a ≤ ‖z‖}) :=
  ((continuousOn_weightedIntegrand hf d j).mono (fun z hz => lt_of_lt_of_le h hz)).aestronglyMeasurable (measurableSet_le_norm a)

theorem weightedIntegrand_nonneg (f : ℂ → A) (d : ℝ) (j : ℕ) (z : ℂ) : 0 ≤ coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j f z ^ 2 := by
  have := coshWeight_pos z
  positivity

theorem expWeightedDerivL2BoundOutsideBall_zero_of_nonneg {f : ℂ → A} {R₁ a d C : ℝ} {j : ℕ} (hf : ContDiffOn ℝ ∞ f (openExterior R₁)) (h : R₁ < a)
    (hd : 0 ≤ d) (hF : ExpWeightedDerivL2BoundOutsideBall a d j C f) : ExpWeightedDerivL2BoundOutsideBall a 0 j C f := by
  have hle : ∀ z ∈ {z : ℂ | a ≤ ‖z‖}, coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm j f z ^ 2 ≤
      coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j f z ^ 2 := by
    intro z _
    have : Real.exp (0 * ‖z‖) ≤ Real.exp (d * ‖z‖) := Real.exp_le_exp.2 (by nlinarith [norm_nonneg z])
    have := coshWeight_pos z
    gcongr
  have hI : IntegrableOn (fun z => coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm j f z ^ 2) {z | a ≤ ‖z‖} :=
    Integrable.mono' hF.1 (aestronglyMeasurable_weightedIntegrand hf h 0 j) (ae_restrict_of_forall_mem (measurableSet_le_norm a) fun z hz => by
      rw [Real.norm_of_nonneg (weightedIntegrand_nonneg f 0 j z)]; exact hle z hz)
  exact ⟨hI, (setIntegral_mono_on hI hF.1 (measurableSet_le_norm a) hle).trans hF.2⟩

theorem expWeightedDerivL2BoundOutsideBall_of_weightedL2BoundAwayFromOrigin {f g : ℂ → A} {C R₀ : ℝ} {j : ℕ} (hF : WeightedL2BoundAwayFromOrigin 0 j C f) (hR : 1 / 2 ≤ R₀)
    (hfg : ∀ z : ℂ, R₀ ≤ ‖z‖ → iteratedFDerivNorm j f z = iteratedFDerivNorm j g z) : ExpWeightedDerivL2BoundOutsideBall R₀ 0 j C g := by
  have hsub : {z : ℂ | R₀ ≤ ‖z‖} ⊆ {z | 1 / 2 ≤ ‖z‖} := fun z hz => le_trans hR hz
  have hI : IntegrableOn (fun z => coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm j f z ^ 2) {z | R₀ ≤ ‖z‖} :=
    hF.1.mono_set hsub
  have heq : Set.EqOn (fun z => coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm j f z ^ 2)
      (fun z => coshWeight z * Real.exp (0 * ‖z‖) * iteratedFDerivNorm j g z ^ 2) {z | R₀ ≤ ‖z‖} := fun z hz => by
    simp only [hfg z hz]
  refine ⟨hI.congr_fun heq (measurableSet_le_norm R₀), ?_⟩
  rw [← setIntegral_congr_fun (measurableSet_le_norm R₀) heq]
  exact (setIntegral_mono_set hF.1 (Eventually.of_forall fun z => weightedIntegrand_nonneg f 0 j z)
    hsub.eventuallyLE).trans hF.2

def compactPartBound (b d B : ℝ) : ℝ := Real.exp (2 * b) * Real.exp (|d| * b) * B ^ 2 * volume.real (closedBall (0 : ℂ) b)

theorem cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.2 (le_abs_self x)
  have h2 : Real.exp (-x) ≤ Real.exp |x| := Real.exp_le_exp.2 (neg_le_abs x)
  linarith

theorem coshWeight_le_exp {z : ℂ} {b : ℝ} (hz : ‖z‖ ≤ b) : coshWeight z ≤ Real.exp (2 * b) := by
  have h1 : Real.cosh z.re ≤ Real.exp b :=
    (cosh_le_exp_abs _).trans (Real.exp_le_exp.2 ((Complex.abs_re_le_norm z).trans hz))
  have h2 : Real.cosh z.im ≤ Real.exp b :=
    (cosh_le_exp_abs _).trans (Real.exp_le_exp.2 ((Complex.abs_im_le_norm z).trans hz))
  have : Real.exp (2 * b) = Real.exp b * Real.exp b := by rw [← Real.exp_add]; ring_nf
  rw [this]
  exact mul_le_mul h1 h2 (Real.cosh_pos _).le (Real.exp_pos _).le

theorem expWeightedDerivL2BoundOutsideBall_of_bounded_annulus {f : ℂ → A} {R₁ a b d B Cb : ℝ} {j : ℕ} (hf : ContDiffOn ℝ ∞ f (openExterior R₁)) (h1 : R₁ < a)
    (hB : ∀ z : ℂ, a ≤ ‖z‖ → ‖z‖ ≤ b → iteratedFDerivNorm j f z ≤ B) (hF : ExpWeightedDerivL2BoundOutsideBall b d j Cb f) :
    ExpWeightedDerivL2BoundOutsideBall a d j (Cb + compactPartBound b d B) f := by
  set g := fun z => coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j f z ^ 2 with hg
  set S := {z : ℂ | a ≤ ‖z‖}
  set T := {z : ℂ | ‖z‖ < b}
  have hT : MeasurableSet T := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hsubB : S ∩ T ⊆ closedBall (0 : ℂ) b := fun z hz => by
    rw [mem_closedBall_zero_iff]; exact hz.2.le
  have hfin : volume (S ∩ T) < ⊤ := (measure_mono hsubB).trans_lt measure_closedBall_lt_top
  set K := Real.exp (2 * b) * Real.exp (|d| * b) * B ^ 2 with hK
  have hbound : ∀ z ∈ S ∩ T, ‖g z‖ ≤ K := by
    intro z hz
    rw [Real.norm_of_nonneg (weightedIntegrand_nonneg f d j z)]
    have hzb : ‖z‖ ≤ b := hz.2.le
    have e1 := coshWeight_le_exp hzb
    have e2 : Real.exp (d * ‖z‖) ≤ Real.exp (|d| * b) := Real.exp_le_exp.2
      ((mul_le_mul_of_nonneg_right (le_abs_self d) (norm_nonneg z)).trans
        (mul_le_mul_of_nonneg_left hzb (abs_nonneg d)))
    have e3 : iteratedFDerivNorm j f z ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB z hz.1 hzb) 2
    have := coshWeight_pos z
    exact mul_le_mul (mul_le_mul e1 e2 (by positivity) (by positivity)) e3 (by positivity) (by positivity)
  have hI1 : IntegrableOn g (S ∩ T) :=
    ⟨(aestronglyMeasurable_weightedIntegrand hf h1 d j).mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl),
      HasFiniteIntegral.restrict_of_bounded (C := K) hfin (ae_restrict_of_forall_mem ((measurableSet_le_norm a).inter hT) hbound)⟩
  have hI2 : IntegrableOn g (S \ T) := hF.1.mono_set (fun z hz => show b ≤ ‖z‖ from not_lt.1 hz.2)
  have hIS : IntegrableOn g S := by
    have := hI1.union hI2
    rwa [Set.inter_union_sdiff] at this
  refine ⟨hIS, ?_⟩
  rw [← integral_inter_add_sdiff hT hIS]
  have e1 : ∫ z in S ∩ T, g z ≤ K * volume.real (closedBall (0 : ℂ) b) := by
    have h := norm_setIntegral_le_of_norm_le_const hfin hbound
    rw [Real.norm_eq_abs] at h
    have hK0 : 0 ≤ K := by positivity
    exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left
      (measureReal_mono hsubB measure_closedBall_lt_top.ne) hK0))
  have e2 : ∫ z in S \ T, g z ≤ ∫ z in {z : ℂ | b ≤ ‖z‖}, g z :=
    setIntegral_mono_set hF.1 (Eventually.of_forall fun z => weightedIntegrand_nonneg f d j z)
      (Eventually.of_forall fun z (hz : z ∈ S \ T) => show b ≤ ‖z‖ from not_lt.1 hz.2)
  have e3 := hF.2
  simp only [compactPartBound]
  linarith

end

theorem conformalCoordChange_restrict_leftHalfPlane {τ : ℝ} (h : ConformalCoordChange Set.univ (cylinderMetric τ) puncturedPlane (warpedMetric τ) Complex.exp (fun w => w.im)) (s : ℝ) :
    ConformalCoordChange (leftHalfPlane s) (cylinderMetric τ) (puncturedPlane ∩ ball 0 (Real.exp s)) (warpedMetric τ) Complex.exp (fun w => w.im) where
  isSmoothPositiveOn_source := isSmoothPositiveOn_mono h.isSmoothPositiveOn_source (isOpen_leftHalfPlane s) (Set.subset_univ _)
  isSmoothPositiveOn_target := isSmoothPositiveOn_mono h.isSmoothPositiveOn_target (isOpen_compl_singleton.inter isOpen_ball) Set.inter_subset_left
  differentiableOn := h.differentiableOn.mono (Set.subset_univ _)
  mapsTo := fun w hw => ⟨Complex.exp_ne_zero w, by
    rw [mem_ball_zero_iff, Complex.norm_exp]; exact Real.exp_lt_exp.2 hw⟩
  contDiffOn_arg := h.contDiffOn_arg.mono (Set.subset_univ _)
  deriv_eq := fun z _ => h.deriv_eq z (Set.mem_univ _)
  firstFiberWarp_eq := fun z _ => h.firstFiberWarp_eq z (Set.mem_univ _)
  secondFiberWarp_eq := fun z _ => h.secondFiberWarp_eq z (Set.mem_univ _)

theorem norm_quaternionMul_of_norm_eq_one (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) {a : ℍ} (ha : ‖a‖ = 1) (v : MatterSpace) : ‖bifundamentalDoubletFirstRep.quaternionMul a v‖ = ‖v‖ := by
  have h : star a * a = 1 := (quaternion_star_mul_self_eq_one_iff_norm a).2 ha
  have h1 : ⟪bifundamentalDoubletFirstRep.quaternionMul a v, bifundamentalDoubletFirstRep.quaternionMul a v⟫ = ⟪v, v⟫ := by
    rw [hV.inner_quaternionMul_left, ← mul_apply_eq_comp, ← hV.quaternionMul_mul, h, hV.quaternionMul_one]; rfl
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, h1]

theorem norm_groupAction_of_mem_unitary (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    ‖bifundamentalDoubletFirstRep.groupAction g v‖ = ‖v‖ := by
  have h : star g * g = 1 := hg.1
  have h1 : ⟪bifundamentalDoubletFirstRep.groupAction g v, bifundamentalDoubletFirstRep.groupAction g v⟫ = ⟪v, v⟫ := by
    rw [hV.inner_groupAction_left, ← mul_apply_eq_comp, ← hV.groupAction_mul, h, hV.groupAction_one]; rfl
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, h1]

theorem norm_quaternionExpJ (α : ℝ) : ‖quaternionExpJ α‖ = 1 := by
  apply norm_eq_one_of_sum_sq_eq_one
  simp only [quaternionExpJ, quaternionMk_re, quaternionMk_imI, quaternionMk_imJ, quaternionMk_imK]
  nlinarith [Real.sin_sq_add_cos_sq α]

theorem doubletCouplings_pos {t₀ t' : ℝ} (h₀ : 1 ≤ t₀) (h' : 2 < t') (f : GaugeFactor 2 2) : 0 < doubletCouplings t₀ t' f := by
  rcases f with i | i <;> fin_cases i <;> simp [doubletCouplings] <;> linarith

theorem doubletFirstDefect_nonneg {t₀ t' : ℝ} (h₀ : 1 ≤ t₀) (h' : 2 < t') (v : MatterSpace) : 0 ≤ doubletFirstDefect t₀ t' v := by
  unfold doubletFirstDefect doubletFirstSumOfSquares vectorEntriesSqSum
  refine add_nonneg (add_nonneg ?_ (mul_nonneg (by linarith) ?_)) (mul_nonneg (by linarith) ?_) <;> positivity

theorem defectDensity_nonneg {t₀ t' : ℝ} (h₀ : 1 ≤ t₀) (h' : 2 < t') (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) :
    0 ≤ planarDefectDensity t₀ t' m c z := by
  unfold planarDefectDensity
  have h1 : 0 ≤ couplingWeightedNormSq (doubletCouplings t₀ t') (antiSelfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z)) := by
    unfold couplingWeightedNormSq
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun α _ =>
      div_nonneg (sq_nonneg _) (doubletCouplings_pos h₀ h' _).le
  have h2 := doubletFirstDefect_nonneg h₀ h' (c z).snd
  positivity

theorem warpedMetric_apply_of_one_le_norm [Fact InterpolatedMetricFamilyProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    (warpedMetric τ).logConformalFactor z = 0 ∧ (warpedMetric τ).firstFiberWarp z = Real.cosh z.re ∧ (warpedMetric τ).secondFiberWarp z = Real.cosh z.im :=
  (((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 τ hτ).2.2.2.2 z).1 hz

theorem eventually_hyperbolicPlaneProductMetric_eq_warpedMetric [Fact InterpolatedMetricFamilyProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : 1 < ‖z‖) (c : ℂ → FieldSpace) :
    ∀ᶠ x in 𝓝 z, hyperbolicPlaneProductMetric.logConformalFactor x = (warpedMetric τ).logConformalFactor x ∧ hyperbolicPlaneProductMetric.firstFiberWarp x = (warpedMetric τ).firstFiberWarp x ∧ hyperbolicPlaneProductMetric.secondFiberWarp x = (warpedMetric τ).secondFiberWarp x ∧ c x = c x := by
  filter_upwards [(isOpen_openExterior 1).mem_nhds hz] with x hx
  obtain ⟨h1, h2, h3⟩ := warpedMetric_apply_of_one_le_norm hτ (le_of_lt hx)
  exact ⟨by rw [h1]; rfl, by rw [h2]; rfl, by rw [h3]; rfl, rfl⟩

theorem equations_defectDensity_eq_warpedMetric_of_one_lt_norm [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : 1 < ‖z‖)
    (c : ℂ → FieldSpace) : (∀ t, fieldEquations t hyperbolicPlaneProductMetric c z = fieldEquations t (warpedMetric τ) c z) ∧
      ∀ t₀ t', planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z = planarDefectDensity t₀ t' (warpedMetric τ) c z := by
  have h := (Fact.out : SeedReferenceProperties).2.2.2.2.2.2 hyperbolicPlaneProductMetric (warpedMetric τ) c c z (eventually_hyperbolicPlaneProductMetric_eq_warpedMetric hτ hz c)
  exact ⟨fun t => (h.1 t).1, h.2.1⟩

theorem potentialRe_hyperbolicPlaneProductMetric (c : ℂ → FieldSpace) (z : ℂ) : potentialRe hyperbolicPlaneProductMetric c z = (c z).fst 0 := by simp [potentialRe, hyperbolicPlaneProductMetric]
theorem potentialIm_hyperbolicPlaneProductMetric (c : ℂ → FieldSpace) (z : ℂ) : potentialIm hyperbolicPlaneProductMetric c z = (c z).fst 2 := by simp [potentialIm, hyperbolicPlaneProductMetric]

end WeightedDerivativeDecay
end MonopoleEquations
