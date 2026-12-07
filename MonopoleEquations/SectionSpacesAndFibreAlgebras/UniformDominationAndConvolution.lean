import MonopoleEquations.SectionSpacesAndFibreAlgebras.AtlasJetNormScale
open scoped Topology RealInnerProductSpace ContDiff Manifold
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace SectionMollification

def UniformlyDominated {ι : Type} (F G : ι → ℝ) : Prop := ∃ C, 0 ≤ C ∧ ∀ i, F i ≤ C * G i

section
variable {ι : Type} {F G H F' : ι → ℝ}

theorem UniformlyDominated.of_exists_le_mul (hG : ∀ i, 0 ≤ G i) (h : ∃ C, ∀ i, F i ≤ C * G i) : UniformlyDominated F G := by
  obtain ⟨C, hC⟩ := h
  exact ⟨|C|, abs_nonneg _, fun i => (hC i).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (hG i))⟩

theorem UniformlyDominated.of_le (h : ∀ i, F i ≤ G i) : UniformlyDominated F G :=
  ⟨1, zero_le_one, fun i => by simpa using h i⟩

theorem UniformlyDominated.uniformlyDominated_trans (h : UniformlyDominated F G) (h' : UniformlyDominated G H) : UniformlyDominated F H := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, h'⟩ := h'
  refine ⟨C * D, mul_nonneg hC hD, fun i => (h i).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h' i) hC

theorem UniformlyDominated.add (h : UniformlyDominated F G) (h' : UniformlyDominated F' G) : UniformlyDominated (fun i => F i + F' i) G := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, h'⟩ := h'
  refine ⟨C + D, add_nonneg hC hD, fun i => ?_⟩
  rw [add_mul]
  exact add_le_add (h i) (h' i)

theorem UniformlyDominated.const_mul (h : UniformlyDominated F G) {c : ℝ} (hc : 0 ≤ c) : UniformlyDominated (fun i => c * F i) G := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨c * C, mul_nonneg hc hC, fun i => ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) hc

theorem UniformlyDominated.sum {α : Type} (s : Finset α) {F : α → ι → ℝ} (h : ∀ a, UniformlyDominated (F a) G) :
    UniformlyDominated (fun i => ∑ a ∈ s, F a i) G := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun i => by simp⟩
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

theorem UniformlyDominated.sqrt (h : UniformlyDominated F G) : UniformlyDominated (fun i => √(F i)) (fun i => √(G i)) := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨√C, Real.sqrt_nonneg _, fun i => ?_⟩
  rw [← Real.sqrt_mul hC]
  exact Real.sqrt_le_sqrt (h i)

theorem UniformlyDominated.comp {ι' : Type} (h : UniformlyDominated F G) (φ : ι' → ι) :
    UniformlyDominated (fun i => F (φ i)) (fun i => G (φ i)) := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun i => h _⟩
end

section
variable {A A' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup A'] [NormedSpace ℝ A'] {L U : Set RealFourSpace}

def smoothVanishingOff (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] (L : Set RealFourSpace) : Submodule ℝ (RealFourSpace → A) where
  carrier := {f | ContDiff ℝ ∞ f ∧ ∀ x ∉ L, f x = 0}
  add_mem' := fun {f g} hf hg => ⟨hf.1.add hg.1, fun x hx => by simp [hf.2 x hx, hg.2 x hx]⟩
  zero_mem' := ⟨contDiff_const, fun _ _ => rfl⟩
  smul_mem' := fun c f hf => ⟨hf.1.const_smul c, fun x hx => by simp [hf.2 x hx]⟩

theorem eventuallyEq_zero_of_not_mem (hL : IsClosed L) {f : RealFourSpace → A} (h : ∀ x ∉ L, f x = 0) {x : RealFourSpace} (hx : x ∉ L) :
    f =ᶠ[𝓝 x] fun _ => 0 :=
  Filter.eventually_of_mem (hL.isOpen_compl.mem_nhds hx) fun y hy => h y hy

theorem smoothVanishingOff.tsupport_subset (hL : IsClosed L) {f : RealFourSpace → A} (h : f ∈ smoothVanishingOff A L) : tsupport f ⊆ L :=
  closure_minimal (fun x hx => by_contra fun hn => hx (h.2 x hn)) hL

theorem smoothVanishingOff.hasCompactSupport (hL : IsCompact L) {f : RealFourSpace → A} (h : f ∈ smoothVanishingOff A L) : HasCompactSupport f :=
  HasCompactSupport.intro hL h.2

theorem mem_smoothVanishingOff_of_contDiffOn (hL : IsClosed L) (hU : IsOpen U) (hLU : L ⊆ U) {f : RealFourSpace → A}
    (hf : ContDiffOn ℝ ∞ f U) (h : ∀ x ∉ L, f x = 0) : f ∈ smoothVanishingOff A L := by
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, h⟩
  by_cases hx : x ∈ U
  · exact hf.contDiffAt (hU.mem_nhds hx)
  · exact contDiffAt_const.congr_of_eventuallyEq (eventuallyEq_zero_of_not_mem hL h fun h' => hx (hLU h'))

theorem smul_mem_smoothVanishingOff (hL : IsClosed L) (hU : IsOpen U) (hLU : L ⊆ U) {α : RealFourSpace → ℝ} (hα : α ∈ smoothVanishingOff ℝ L)
    {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) : (fun x => α x • f x) ∈ smoothVanishingOff A L :=
  mem_smoothVanishingOff_of_contDiffOn hL hU hLU (hα.1.contDiffOn.smul hf) fun x hx => by rw [hα.2 x hx, zero_smul]

theorem apply_mem_smoothVanishingOff (hL : IsClosed L) (hU : IsOpen U) (hLU : L ⊆ U) {c : RealFourSpace → A →L[ℝ] A'}
    (hc : c ∈ smoothVanishingOff (A →L[ℝ] A') L) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) :
    (fun x => c x (f x)) ∈ smoothVanishingOff A' L :=
  mem_smoothVanishingOff_of_contDiffOn hL hU hLU (hc.1.contDiffOn.clm_apply hf) fun x hx => by rw [hc.2 x hx]; rfl

theorem firstOrderOp_congr {a : RealFourSpace → (RealFourSpace →L[ℝ] A) →L[ℝ] A'} {b : RealFourSpace → A →L[ℝ] A'} {f g : RealFourSpace → A} {x : RealFourSpace}
    (h : f =ᶠ[𝓝 x] g) : firstOrderOp a b f x = firstOrderOp a b g x := by
  unfold firstOrderOp; rw [h.fderiv_eq, h.eq_of_nhds]

theorem firstOrderOp_eq_zero_of_eventuallyEq {a : RealFourSpace → (RealFourSpace →L[ℝ] A) →L[ℝ] A'} {b : RealFourSpace → A →L[ℝ] A'} {f : RealFourSpace → A} {x : RealFourSpace}
    (h : f =ᶠ[𝓝 x] fun _ => 0) : firstOrderOp a b f x = 0 := by
  rw [firstOrderOp_congr h]; simp [firstOrderOp]

theorem contDiffOn_firstOrderOp (hU : IsOpen U) {a : RealFourSpace → (RealFourSpace →L[ℝ] A) →L[ℝ] A'} {b : RealFourSpace → A →L[ℝ] A'}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (firstOrderOp a b f) U :=
  (ha.clm_apply (hf.fderiv_of_isOpen hU (m := ∞) (by simp))).add (hb.clm_apply hf)

theorem firstOrderOp_mem_smoothVanishingOff (hL : IsClosed L) (hU : IsOpen U) (hLU : L ⊆ U)
    {a : RealFourSpace → (RealFourSpace →L[ℝ] A) →L[ℝ] A'} {b : RealFourSpace → A →L[ℝ] A'}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) {f : RealFourSpace → A} (hf : f ∈ smoothVanishingOff A L) :
    firstOrderOp a b f ∈ smoothVanishingOff A' L :=
  mem_smoothVanishingOff_of_contDiffOn hL hU hLU (contDiffOn_firstOrderOp hU ha hb hf.1.contDiffOn) fun _ hx => firstOrderOp_eq_zero_of_eventuallyEq (eventuallyEq_zero_of_not_mem hL hf.2 hx)

theorem jetNormSq_nonneg (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) : 0 ≤ jetNormSq k f x :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem integralJetNormSq_nonneg (K : Set RealFourSpace) (k : ℕ) (f : RealFourSpace → A) : 0 ≤ integralJetNormSq K k f :=
  integral_nonneg fun x => jetNormSq_nonneg k f x

theorem continuousOn_jetNormSq (k : ℕ) (hU : IsOpen U) {f : RealFourSpace → A} (hf : ContDiffOn ℝ ∞ f U) :
    ContinuousOn (jetNormSq k f) U := by
  refine continuousOn_finsetSum _ fun j _ => ContinuousOn.pow (ContinuousOn.norm ?_) 2
  exact (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hU.uniqueDiffOn).congr
    fun x hx => (iteratedFDerivWithin_of_isOpen j hU hx).symm

theorem integralJetNormSq_le_univ_of_hasCompactSupport {K : Set RealFourSpace} (k : ℕ) {f : RealFourSpace → A} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : integralJetNormSq K k f ≤ integralJetNormSq Set.univ k f := by
  have h1 : Continuous (jetNormSq k f) :=
    continuousOn_univ.1 (continuousOn_jetNormSq k isOpen_univ hf.contDiffOn)
  have h2 : HasCompactSupport (jetNormSq k f) := by
    refine HasCompactSupport.intro hc fun x hx => ?_
    refine Finset.sum_eq_zero fun j _ => ?_
    have : iteratedFDeriv ℝ j f x = 0 := by
      by_contra h
      exact hx (support_iteratedFDeriv_subset j h)
    simp [this]
  unfold integralJetNormSq
  rw [Measure.restrict_univ]
  exact setIntegral_le_integral (h1.integrable_of_hasCompactSupport h2)
    (Eventually.of_forall fun x => jetNormSq_nonneg k f x)

theorem integralJetNormSq_le_mul_of_forall_le {K : Set RealFourSpace} {f : RealFourSpace → A} {g : RealFourSpace → A'} {C : ℝ} {j k : ℕ} (hK : IsCompact K)
    (hf : ContinuousOn (jetNormSq k f) K) (hg : ContinuousOn (jetNormSq j g) K)
    (h : ∀ x ∈ K, jetNormSq k f x ≤ C * jetNormSq j g x) : integralJetNormSq K k f ≤ C * integralJetNormSq K j g := by
  unfold integralJetNormSq
  rw [← integral_const_mul]
  exact setIntegral_mono_on (hf.integrableOn_compact hK) ((hg.integrableOn_compact hK).const_mul C)
    hK.measurableSet h

theorem continuous_rescaledMollifier {ρ : RealFourSpace → ℝ} (hρ : IsMollifierProfile ρ) (n : ℕ) : Continuous (rescaledMollifier ρ n) :=
  continuous_const.mul (hρ.contDiff.continuous.comp (continuous_const_smul _))

theorem integrable_convolve_integrand {ρ : RealFourSpace → ℝ} (hρ : Continuous ρ) (hL : IsCompact L) {f : RealFourSpace → A} (hf : f ∈ smoothVanishingOff A L)
    (x : RealFourSpace) : Integrable fun y => ρ (x - y) • f y := by
  refine Continuous.integrable_of_hasCompactSupport
    ((hρ.comp (continuous_const.sub continuous_id)).smul hf.1.continuous) ?_
  exact HasCompactSupport.intro hL fun y hy => by rw [hf.2 y hy, smul_zero]

theorem convolve_add {ρ : RealFourSpace → ℝ} (hρ : Continuous ρ) (hL : IsCompact L) {f g : RealFourSpace → A} (hf : f ∈ smoothVanishingOff A L)
    (hg : g ∈ smoothVanishingOff A L) (x : RealFourSpace) : convolve ρ (fun y => f y + g y) x = convolve ρ f x + convolve ρ g x := by
  unfold convolve
  simp only [smul_add]
  exact integral_add (integrable_convolve_integrand hρ hL hf x) (integrable_convolve_integrand hρ hL hg x)

theorem convolve_smul {ρ : RealFourSpace → ℝ} (c : ℝ) (f : RealFourSpace → A) (x : RealFourSpace) :
    convolve ρ (fun y => c • f y) x = c • convolve ρ f x := by
  unfold convolve
  rw [← integral_smul]
  simp only [smul_comm c]
end

theorem exists_isMollifierProfile : ∃ ρ, IsMollifierProfile ρ := by
  let f : ContDiffBump (0 : RealFourSpace) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨f.normed volume, f.contDiff_normed, fun x hx => ?_, f.nonneg_normed, f.normed_neg,
    f.integral_normed⟩
  rw [← Function.notMem_support, f.support_normed_eq]
  simpa [f] using hx

theorem exists_smooth_cutoff_eq_one_on {L U : Set RealFourSpace} (hL : IsCompact L) (hU : IsOpen U) (h : L ⊆ U) :
    ∃ (L' : Set RealFourSpace) (θ : RealFourSpace → ℝ), IsCompact L' ∧ L' ⊆ U ∧ θ ∈ smoothVanishingOff ℝ L' ∧ ∀ x ∈ L, θ x = 1 := by
  obtain ⟨L', h1, h2, h3⟩ := exists_compact_between hL hU h
  obtain ⟨f, h4, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, RealFourSpace)
    (n := (⊤ : ℕ∞)) hL.isClosed h2
  exact ⟨L', f, h1, h3, ⟨contMDiff_iff_contDiff.1 f.contMDiff, h0⟩,
    fun x hx => h4.self_of_nhdsSet x hx⟩

theorem contDiff_det : ContDiff ℝ ∞ fun M : RealFourSpace →L[ℝ] RealFourSpace => M.det := by
  have : (fun M : RealFourSpace →L[ℝ] RealFourSpace => M.det) = fun M => ∑ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (EuclideanSpace.single i 1) (σ i) := by
    funext M
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
      Matrix.det_apply']
    simp [LinearMap.toMatrix_apply]
  rw [this]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  exact (piLpProj ℝ (σ i) : RealFourSpace →L[ℝ] ℝ).contDiff.comp (contDiff_id.clm_apply contDiff_const)

theorem det_ne_zero_of_isSmoothOn {e : Frame} {U : Set RealFourSpace} (h : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) :
    (e x).det ≠ 0 := by
  obtain ⟨M, hM⟩ := h.isInvertible x hx
  rw [← hM]
  exact (LinearEquiv.isUnit_det' M.toLinearEquiv).ne_zero

theorem volumeDensity_ne_zero {e : Frame} {U : Set RealFourSpace} (h : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) :
    e.volumeDensity x ≠ 0 := inv_ne_zero (abs_ne_zero.2 (det_ne_zero_of_isSmoothOn h hx))

theorem contDiffOn_volumeDensity {e : Frame} {U : Set RealFourSpace} (h : e.IsSmoothOn U) : ContDiffOn ℝ ∞ e.volumeDensity U :=
  ((contDiff_det.comp_contDiffOn h.contDiffOn).abs fun _ hx => det_ne_zero_of_isSmoothOn h hx).inv
    fun _ hx => abs_ne_zero.2 (det_ne_zero_of_isSmoothOn h hx)

end SectionMollification
end MonopoleEquations
