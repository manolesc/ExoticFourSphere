import MonopoleEquations.APrioriEstimates.AffineRescaledFrame
import MonopoleEquations.APrioriEstimates.RescaledCovariantDerivBounds
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RescaledRegularity

section
variable {E E' W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem norm_iteratedFDeriv_comp_affine_le (M : E →L[ℝ] E') (a : E') {S : Set E'} (hS : IsOpen S) {f : E' → W}
    (hf : ContDiffOn ℝ ∞ f S) {z : E} (hz : a + M z ∈ S) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => f (a + M y)) z‖ ≤ ‖iteratedFDeriv ℝ j f (a + M z)‖ * ‖M‖ ^ j := by
  let S' : Set E' := (fun w => a + w) ⁻¹' S
  have hS' : IsOpen S' := hS.preimage (by fun_prop)
  have hf' : ContDiffOn ℝ ∞ (fun w => f (a + w)) S' :=
    hf.comp (by fun_prop) (fun _ h => h)
  have hT : IsOpen (M ⁻¹' S') := hS'.preimage M.continuous
  have h := M.iteratedFDerivWithin_comp_right hf' hS'.uniqueDiffOn hT.uniqueDiffOn (x := z) hz
    (i := j) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen j hT (show z ∈ M ⁻¹' S' from hz),
    iteratedFDerivWithin_of_isOpen j hS' (show M z ∈ S' from hz), iteratedFDeriv_comp_add_left] at h
  have h' : ((fun w => f (a + w)) ∘ M) = fun y => f (a + M y) := rfl
  rw [← h', h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
  simp

theorem exists_bound_iteratedFDeriv_comp_snd {f : E' → W} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (d : ℕ) :
    ∃ C, ∀ j ≤ d, ∀ z : E × E', ‖iteratedFDeriv ℝ j (fun z : E × E' => f z.2) z‖ ≤ C := by
  have h1 : ∀ j : ℕ, ∃ C, ∀ v, ‖iteratedFDeriv ℝ j f v‖ ≤ C := fun j =>
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hc.iteratedFDeriv j)
  choose C hC using h1
  refine ⟨∑ j ∈ Finset.range (d + 1), |C j|, fun j hj z => ?_⟩
  have h := norm_iteratedFDeriv_comp_affine_le (ContinuousLinearMap.snd ℝ E E') 0 isOpen_univ hf.contDiffOn (z := z)
    (mem_univ _) j
  simp only [zero_add, ContinuousLinearMap.coe_snd'] at h
  have h2 : ‖ContinuousLinearMap.snd ℝ E E'‖ ^ j ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..)
  refine h.trans ((mul_le_of_le_one_right (norm_nonneg _) h2).trans ((hC j _).trans
    ((le_abs_self _).trans ?_)))
  exact Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (by omega))
end

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W]

def fibreCutoff (K : ℝ) (v : V) : ℝ := Real.smoothTransition (2 - 4 * ‖v‖ ^ 2 / K ^ 2)

theorem contDiff_fibreCutoff (K : ℝ) : ContDiff ℝ ∞ (fibreCutoff K : V → ℝ) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const _))

theorem fibreCutoff_eq_one {K : ℝ} (hK : 0 < K) {v : V} (hv : 2 * ‖v‖ ≤ K) : fibreCutoff K v = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have : 4 * ‖v‖ ^ 2 / K ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [norm_nonneg v]
  linarith

theorem fibreCutoff_eq_zero {K : ℝ} (hK : 0 < K) {v : V} (hv : 3 * K / 4 ≤ ‖v‖) : fibreCutoff K v = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have : 2 ≤ 4 * ‖v‖ ^ 2 / K ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith

theorem hasCompactSupport_fibreCutoff [FiniteDimensional ℝ V] {K : ℝ} (hK : 0 < K) : HasCompactSupport (fibreCutoff K : V → ℝ) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : V) K) fun v hv => fibreCutoff_eq_zero hK ?_
  rw [mem_closedBall_zero_iff, not_le] at hv
  linarith

def cutoffShiftedNonlinearity (K : ℝ) (G : V → W) (N : RealFourSpace × V → W) (z : RealFourSpace × V) : W := fibreCutoff K z.2 • (N z + G z.2)

theorem contDiffOn_cutoffShiftedNonlinearity (K : ℝ) {G : V → W} (hG : ContDiff ℝ ∞ G) {N : RealFourSpace × V → W} {U : Set RealFourSpace}
    (hN : ContDiffOn ℝ ∞ N (U ×ˢ univ)) : ContDiffOn ℝ ∞ (cutoffShiftedNonlinearity K G N) (U ×ˢ univ) :=
  ((contDiff_fibreCutoff K).comp contDiff_snd).contDiffOn.smul (hN.add (hG.comp contDiff_snd).contDiffOn)

theorem exists_bound_iteratedFDeriv_cutoffShiftedNonlinearity [FiniteDimensional ℝ V] (hU : UniformContDiffBoundClosure) {K : ℝ} (hK : 0 < K) {G : V → W}
    (hG : ContDiff ℝ ∞ G) (d : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (U : Set RealFourSpace) (N : RealFourSpace × V → W), IsOpen U →
    SmoothBoundedNonlinearity N U d K → ∀ j ≤ d, ∀ x ∈ U, ∀ v, ‖iteratedFDeriv ℝ j (cutoffShiftedNonlinearity K G N) (x, v)‖ ≤ C := by
  let ι := {p : Set RealFourSpace × (RealFourSpace × V → W) // IsOpen p.1 ∧ SmoothBoundedNonlinearity p.2 p.1 d K}
  let S : ι → Set (RealFourSpace × V) := fun n => n.1.1 ×ˢ ball 0 K
  have hS : ∀ n, IsOpen (S n) := fun n => n.2.1.prod isOpen_ball
  have h1 : UniformContDiffBound ⊤ S d fun n => n.1.2 := ⟨K, Eventually.of_forall fun n => ⟨hS n,
    n.2.2.contDiffOn.mono (prod_mono subset_rfl (subset_univ _)), fun j hj y hy =>
      n.2.2.norm_iteratedFDeriv_le j hj y.1 hy.1 y.2 (mem_ball_zero_iff.1 hy.2).le⟩⟩
  obtain ⟨C1, hC1⟩ := exists_bound_iteratedFDeriv_comp_snd (E := RealFourSpace) (contDiff_fibreCutoff (V := V) K) (hasCompactSupport_fibreCutoff hK) d
  have h2 : UniformContDiffBound ⊤ S d fun _ (z : RealFourSpace × V) => fibreCutoff K z.2 := ⟨C1, Eventually.of_forall fun n => ⟨hS n,
    ((contDiff_fibreCutoff K).comp contDiff_snd).contDiffOn, fun j hj y _ => hC1 j hj y⟩⟩
  have hs : ContDiff ℝ ∞ fun v : V => fibreCutoff K v • G v := (contDiff_fibreCutoff K).smul hG
  obtain ⟨C2, hC2⟩ := exists_bound_iteratedFDeriv_comp_snd (E := RealFourSpace) hs ((hasCompactSupport_fibreCutoff hK).smul_right) d
  have h3 : UniformContDiffBound ⊤ S d fun _ (z : RealFourSpace × V) => fibreCutoff K z.2 • G z.2 := ⟨C2, Eventually.of_forall fun n =>
    ⟨hS n, (hs.comp contDiff_snd).contDiffOn, fun j hj y _ => hC2 j hj y⟩⟩
  have h4 := uniformContDiffBound_add hU (uniformContDiffBound_bilinear hU (ContinuousLinearMap.lsmul ℝ ℝ) h2 h1) h3
  have h5 : UniformContDiffBound ⊤ S d fun n => cutoffShiftedNonlinearity K G n.1.2 :=
    uniformContDiffBound_congr hU h4 fun n z _ => by simp [cutoffShiftedNonlinearity]
  obtain ⟨C, hC⟩ := h5
  refine ⟨max C 0, le_max_right _ _, fun U N hUo hN j hj x hx v => ?_⟩
  by_cases hv : ‖v‖ < K
  · exact ((eventually_top.1 hC ⟨(U, N), hUo, hN⟩).2.2 j hj (x, v)
      ⟨hx, mem_ball_zero_iff.2 hv⟩).trans (le_max_left _ _)
  · have hev : cutoffShiftedNonlinearity K G N =ᶠ[𝓝 (x, v)] fun _ => 0 := by
      have ho : IsOpen {z : RealFourSpace × V | 3 * K / 4 < ‖z.2‖} := isOpen_lt continuous_const (by fun_prop)
      filter_upwards [ho.mem_nhds (show 3 * K / 4 < ‖v‖ by linarith)] with z hz
      simp [cutoffShiftedNonlinearity, fibreCutoff_eq_zero hK (le_of_lt hz)]
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    simp

def rescaledNonlinearity (x₀ : RealFourSpace) (ρ : ℝ) (g : RealFourSpace ≃L[ℝ] RealFourSpace) (κ c : ℝ) (N : RealFourSpace × V → W) (z : RealFourSpace × V) : W :=
  c • N (affineRescale x₀ ρ g z.1, κ⁻¹ • z.2)

theorem contDiff_affineRescale (x₀ : RealFourSpace) (ρ : ℝ) (g : RealFourSpace ≃L[ℝ] RealFourSpace) : ContDiff ℝ ∞ (affineRescale x₀ ρ g) :=
  contDiff_const.add (g.contDiff.const_smul ρ)

theorem rescaledNonlinearity_contDiffOn_and_norm_le {x₀ : RealFourSpace} {ρ : ℝ} {g : RealFourSpace ≃L[ℝ] RealFourSpace} {κ c C δ : ℝ} {N : RealFourSpace × V → W} {U U' : Set RealFourSpace}
    {d : ℕ} (hU : IsOpen U) (hm : MapsTo (affineRescale x₀ ρ g) U' U) (hρ : 0 ≤ ρ)
    (hg : ρ * ‖(g : RealFourSpace →L[ℝ] RealFourSpace)‖ ≤ 1) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hc : 0 ≤ c)
    (hN : ContDiffOn ℝ ∞ N (U ×ˢ univ))
    (hC : ∀ j ≤ d, ∀ x ∈ U, ∀ v, ‖iteratedFDeriv ℝ j N (x, v)‖ ≤ C) (hδ : c * (C * κ⁻¹ ^ d) ≤ δ) :
    ContDiffOn ℝ ∞ (rescaledNonlinearity x₀ ρ g κ c N) (U' ×ˢ univ) ∧
    ∀ j ≤ d, ∀ x ∈ U', ∀ v, ‖iteratedFDeriv ℝ j (rescaledNonlinearity x₀ ρ g κ c N) (x, v)‖ ≤ δ := by
  have hk : 1 ≤ κ⁻¹ := one_le_inv₀ hκ |>.2 hκ1
  have hψ : ContDiff ℝ ∞ fun z : RealFourSpace × V => (affineRescale x₀ ρ g z.1, κ⁻¹ • z.2) :=
    ((contDiff_affineRescale x₀ ρ g).comp contDiff_fst).prodMk (contDiff_snd.const_smul _)
  refine ⟨(hN.comp hψ.contDiffOn fun z hz => ⟨hm hz.1, trivial⟩).const_smul c, ?_⟩
  intro j hj x hx v
  let M : RealFourSpace × V →L[ℝ] RealFourSpace × V :=
    (ρ • (g : RealFourSpace →L[ℝ] RealFourSpace)).prodMap (κ⁻¹ • ContinuousLinearMap.id ℝ V)
  have hM : ∀ z : RealFourSpace × V, (x₀, (0 : V)) + M z = (affineRescale x₀ ρ g z.1, κ⁻¹ • z.2) := fun z => by
    simp [M, affineRescale, Prod.map]
  have hMn : ‖M‖ ≤ κ⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun z => ?_
    have e1 : M z = (ρ • g z.1, κ⁻¹ • z.2) := rfl
    rw [e1, Prod.norm_def]
    refine max_le ?_ ?_
    · rw [norm_smul, Real.norm_of_nonneg hρ]
      have h1 : ‖g z.1‖ ≤ ‖(g : RealFourSpace →L[ℝ] RealFourSpace)‖ * ‖z.1‖ := (g : RealFourSpace →L[ℝ] RealFourSpace).le_opNorm z.1
      have h2 := norm_fst_le z
      have h3 := norm_nonneg z.1
      calc ρ * ‖g z.1‖ ≤ ρ * (‖(g : RealFourSpace →L[ℝ] RealFourSpace)‖ * ‖z.1‖) := by gcongr
        _ = (ρ * ‖(g : RealFourSpace →L[ℝ] RealFourSpace)‖) * ‖z.1‖ := by ring
        _ ≤ κ⁻¹ * ‖z‖ := mul_le_mul (hg.trans hk) h2 h3 (by linarith)
    · rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left (norm_snd_le z) (by linarith)
  have ho : IsOpen (U ×ˢ (univ : Set V)) := hU.prod isOpen_univ
  have hz : (x₀, (0 : V)) + M (x, v) ∈ U ×ˢ (univ : Set V) := by rw [hM]; exact ⟨hm hx, trivial⟩
  have h := norm_iteratedFDeriv_comp_affine_le M (x₀, (0 : V)) ho (hN.const_smul c) hz j
  have hfe : (fun y => c • N ((x₀, (0 : V)) + M y)) = rescaledNonlinearity x₀ ρ g κ c N := by
    funext y; rw [hM]; rfl
  rw [hfe] at h
  refine h.trans (le_trans ?_ hδ)
  have hat : ContDiffAt ℝ j N ((x₀, (0 : V)) + M (x, v)) :=
    (hN.contDiffAt (ho.mem_nhds hz)).of_le (by exact_mod_cast le_top)
  rw [iteratedFDeriv_const_smul_apply' hat, norm_smul, Real.norm_of_nonneg hc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [hM]
  have h1 := hC j hj _ (hm hx) (κ⁻¹ • v)
  exact mul_le_mul h1 ((pow_le_pow_left₀ (norm_nonneg _) hMn j).trans (pow_le_pow_right₀ hk hj))
    (by positivity) ((norm_nonneg _).trans h1)

end RescaledRegularity
end MonopoleEquations
