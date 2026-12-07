import MonopoleEquations.BubblingCompactness.JetDensityInequalities
import MonopoleEquations.BubblingCompactness.FrameSumSecondDerivRules
open scoped ContDiff Topology
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace JetDensityInequalityLimit

theorem jetDensityInequalities_mono {C : ℕ → ℝ → ℝ} {N : ℕ} {κ : ℝ} {e : Frame} {U : Set RealFourSpace} {j : ℕ → RealFourSpace → ℝ}
    (h : JetDensityInequalities C N e U κ j) {U' : Set RealFourSpace} (hU' : U' ⊆ U) (ho : IsOpen U') {N' : ℕ}
    (hN : N' ≤ N) {κ' : ℝ} (hκ : κ ≤ κ') : JetDensityInequalities C N' e U' κ' j where
  frame_isSmoothOn := ⟨ho, h.frame_isSmoothOn.contDiffOn.mono hU', fun x hx => h.frame_isSmoothOn.isInvertible x (hU' hx)⟩
  scale_nonneg := h.scale_nonneg.trans hκ
  contDiffOn k := (h.contDiffOn k).mono hU'
  nonneg k x hx := h.nonneg k x (hU' hx)
  frameGradientSq_le k hk x hx := h.frameGradientSq_le k (hk.trans hN) x (hU' hx)
  le_frameSumSecondDeriv k hk ε hε x hx t ht hj := h.le_frameSumSecondDeriv k (hk.trans hN) ε hε x (hU' hx) t (hκ.trans ht) hj

theorem frameGradientSq_congr {e : Frame} {f g : RealFourSpace → ℝ} {x : RealFourSpace} (h : f =ᶠ[𝓝 x] g) :
    frameGradientSq e f x = frameGradientSq e g x := by
  simp only [frameGradientSq, Frame.directionalDeriv, h.fderiv_eq]

theorem frameSumSecondDeriv_congr {e : Frame} {f g : RealFourSpace → ℝ} {x : RealFourSpace} (h : f =ᶠ[𝓝 x] g) :
    frameSumSecondDeriv e f x = frameSumSecondDeriv e g x := by
  have h2 : ∀ i, e.directionalDeriv i f =ᶠ[𝓝 x] e.directionalDeriv i g := fun i =>
    h.eventuallyEq_nhds.mono fun y hy => by simp only [Frame.directionalDeriv, hy.fderiv_eq]
  exact Finset.sum_congr rfl fun i _ => FrameDirectionalDeriv.directionalDeriv_congr_of_eventuallyEq i (h2 i)

theorem jetDensityInequalities_of_local {C : ℕ → ℝ → ℝ} {N : ℕ} {κ : ℝ} {e' : Frame} {j' : ℕ → RealFourSpace → ℝ} {U : Set RealFourSpace}
    (hκ : 0 ≤ κ)
    (h : ∀ x ∈ U, ∃ U' j, x ∈ U' ∧ U' ⊆ U ∧ (∀ k, EqOn (j k) (j' k) U') ∧ JetDensityInequalities C N e' U' κ j) :
    JetDensityInequalities C N e' U κ j' := by
  choose! V jj hxV hVU heq hB using h
  have hnhds : ∀ x ∈ U, V x ∈ 𝓝 x := fun x hx => (hB x hx).frame_isSmoothOn.isOpen.mem_nhds (hxV x hx)
  have hev : ∀ x ∈ U, ∀ k, j' k =ᶠ[𝓝 x] jj x k := fun x hx k =>
    Filter.mem_of_superset (hnhds x hx) fun y hy => (heq x hx k hy).symm
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun x hx =>
    Filter.mem_of_superset (hnhds x hx) (hVU x hx)
  refine
  { frame_isSmoothOn := ⟨hU, contDiffOn_of_locally_contDiffOn fun x hx => ⟨V x, (hB x hx).frame_isSmoothOn.isOpen, hxV x hx,
        (hB x hx).frame_isSmoothOn.contDiffOn.mono inter_subset_right⟩, fun x hx => (hB x hx).frame_isSmoothOn.isInvertible x (hxV x hx)⟩
    scale_nonneg := hκ
    contDiffOn := fun k => contDiffOn_of_locally_contDiffOn fun x hx => ⟨V x, (hB x hx).frame_isSmoothOn.isOpen,
      hxV x hx, (((hB x hx).contDiffOn k).congr fun y hy => (heq x hx k hy).symm).mono inter_subset_right⟩
    nonneg := fun k x hx => by
      rw [← heq x hx k (hxV x hx)]; exact (hB x hx).nonneg k x (hxV x hx)
    frameGradientSq_le := fun k hk x hx => by
      rw [frameGradientSq_congr (hev x hx k), ← heq x hx k (hxV x hx), ← heq x hx (k + 1) (hxV x hx)]
      exact (hB x hx).frameGradientSq_le k hk x (hxV x hx)
    le_frameSumSecondDeriv := fun k hk ε hε x hx t ht hj => by
      rw [frameSumSecondDeriv_congr (hev x hx k), ← heq x hx (k + 1) (hxV x hx)]
      exact (hB x hx).le_frameSumSecondDeriv k hk ε hε x (hxV x hx) t ht fun i hi => by
        rw [heq x hx i (hxV x hx)]; exact hj i hi }

theorem tendsto_clm_apply {α F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {l : Filter α} {f : α → F →L[ℝ] G} {v : α → F} {f₀ : F →L[ℝ] G} {v₀ : F}
    (hf : Tendsto f l (𝓝 f₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun n => f n (v n)) l (𝓝 (f₀ v₀)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (f₀, v₀)).comp (hf.prodMk_nhds hv)

theorem fderiv_basisVector_apply {e : Frame} {x : RealFourSpace} (h : DifferentiableAt ℝ e x) (i : Fin 4) (w : RealFourSpace) :
    fderiv ℝ (e.basisVector i) x w = fderiv ℝ e x w (EuclideanSpace.single i 1) := by
  have : e.basisVector i = fun y => e y (EuclideanSpace.single i 1) := rfl
  rw [this, fderiv_clm_apply h (differentiableAt_const _)]
  simp

def frameSumSecondDerivCoords (e : Frame) (u : RealFourSpace → ℝ) (x : RealFourSpace) : ℝ :=
  ∑ i, (fderiv ℝ (fderiv ℝ u) x (e.basisVector i x) (e.basisVector i x) +
    fderiv ℝ u x (fderiv ℝ e x (e.basisVector i x) (EuclideanSpace.single i 1)))

theorem frameSumSecondDeriv_eq_frameSumSecondDerivCoords {e : Frame} {U : Set RealFourSpace} {u : RealFourSpace → ℝ} {x : RealFourSpace} (he : e.IsSmoothOn U)
    (hu : ContDiffOn ℝ ∞ u U) (hx : x ∈ U) : frameSumSecondDeriv e u x = frameSumSecondDerivCoords e u x := by
  rw [frameSumSecondDeriv_eq_sum_fderiv he hu hx]
  unfold frameSumSecondDerivCoords
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_basisVector_apply (FrameDirectionalDeriv.differentiableAt_of_contDiffOn he.isOpen he.contDiffOn hx)]

section
variable [Fact TendstoSmoothLocallyProperties] {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {l : Filter ι} {U : Set RealFourSpace}

theorem tendsto_apply_of_tendstoSmoothLocally {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (h : TendstoSmoothLocally l U f g) {x : RealFourSpace} (hx : x ∈ U) :
    Tendsto (fun n => f n x) l (𝓝 (g x)) :=
  (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U f g).1 l h).2.2.1 x hx

theorem tendstoSmoothLocally_fderiv {f : ι → RealFourSpace → W} {g : RealFourSpace → W} (h : TendstoSmoothLocally l U f g) :
    TendstoSmoothLocally l U (fun n => fderiv ℝ (f n)) (fderiv ℝ g) :=
  (((Fact.out : TendstoSmoothLocallyProperties) ι RealFourSpace W U f g).1 l h).2.1

theorem tendsto_frameSumSecondDerivCoords {e : ι → Frame} {e' : Frame} {u : ι → RealFourSpace → ℝ} {u' : RealFourSpace → ℝ}
    (he : TendstoSmoothLocally l U e e') (hu : TendstoSmoothLocally l U u u') {x : RealFourSpace} (hx : x ∈ U) :
    Tendsto (fun n => frameSumSecondDerivCoords (e n) (u n) x) l (𝓝 (frameSumSecondDerivCoords e' u' x)) := by
  have te := tendsto_apply_of_tendstoSmoothLocally he hx
  have tde := tendsto_apply_of_tendstoSmoothLocally (tendstoSmoothLocally_fderiv he) hx
  have tu1 := tendsto_apply_of_tendstoSmoothLocally (tendstoSmoothLocally_fderiv hu) hx
  have tu2 := tendsto_apply_of_tendstoSmoothLocally (tendstoSmoothLocally_fderiv (tendstoSmoothLocally_fderiv hu)) hx
  have tv : ∀ i, Tendsto (fun n => (e n).basisVector i x) l (𝓝 (e'.basisVector i x)) := fun i =>
    tendsto_clm_apply te tendsto_const_nhds
  unfold frameSumSecondDerivCoords
  refine tendsto_finsetSum _ fun i _ => ?_
  exact (tendsto_clm_apply (tendsto_clm_apply tu2 (tv i)) (tv i)).add
    (tendsto_clm_apply tu1 (tendsto_clm_apply (tendsto_clm_apply tde (tv i)) tendsto_const_nhds))

theorem tendsto_frameGradientSq {e : ι → Frame} {e' : Frame} {u : ι → RealFourSpace → ℝ} {u' : RealFourSpace → ℝ}
    (he : TendstoSmoothLocally l U e e') (hu : TendstoSmoothLocally l U u u') {x : RealFourSpace} (hx : x ∈ U) :
    Tendsto (fun n => frameGradientSq (e n) (u n) x) l (𝓝 (frameGradientSq e' u' x)) := by
  have te := tendsto_apply_of_tendstoSmoothLocally he hx
  have tu1 := tendsto_apply_of_tendstoSmoothLocally (tendstoSmoothLocally_fderiv hu) hx
  refine tendsto_finsetSum _ fun i _ => ?_
  exact (tendsto_clm_apply tu1 (tendsto_clm_apply te tendsto_const_nhds)).pow 2
end

theorem jetDensityInequalities_of_tendstoSmoothLocally [Fact TendstoSmoothLocallyProperties] {C : ℕ → ℝ → ℝ} {N : ℕ} {κ : ℝ} {e' : Frame} {j' : ℕ → RealFourSpace → ℝ}
    {U : Set RealFourSpace} {ι : Type} (l : Ultrafilter ι) (e : ι → Frame) (j : ι → ℕ → RealFourSpace → ℝ)
    (hκ : 0 ≤ κ) (he' : e'.IsSmoothOn U) (hce : TendstoSmoothLocally (l : Filter ι) U e e')
    (hcj : ∀ k, TendstoSmoothLocally (l : Filter ι) U (fun n => j n k) (j' k))
    (hloc : ∀ x ∈ U, ∃ ρ > 0, ∀ᶠ n in (l : Filter ι), JetDensityInequalities C N (e n) (ball x ρ) κ (j n)) :
    JetDensityInequalities C N e' U κ j' := by
  have hev : ∀ x ∈ U, ∀ᶠ n in (l : Filter ι), ∃ S, x ∈ S ∧ JetDensityInequalities C N (e n) S κ (j n) := by
    intro x hx
    obtain ⟨ρ, hρ, h⟩ := hloc x hx
    exact h.mono fun n hn => ⟨_, mem_ball_self hρ, hn⟩
  have tj : ∀ k, ∀ x ∈ U, Tendsto (fun n => j n k x) (l : Filter ι) (𝓝 (j' k x)) :=
    fun k x hx => tendsto_apply_of_tendstoSmoothLocally (hcj k) hx
  have tlap : ∀ k, ∀ x ∈ U,
      Tendsto (fun n => frameSumSecondDeriv (e n) (j n k) x) (l : Filter ι) (𝓝 (frameSumSecondDeriv e' (j' k) x)) := by
    intro k x hx
    rw [frameSumSecondDeriv_eq_frameSumSecondDerivCoords he' (hcj k).contDiffOn hx]
    refine (tendsto_frameSumSecondDerivCoords hce (hcj k) hx).congr' ?_
    exact (hev x hx).mono fun n ⟨S, hxS, hB⟩ => (frameSumSecondDeriv_eq_frameSumSecondDerivCoords hB.frame_isSmoothOn (hB.contDiffOn k) hxS).symm
  refine ⟨he', hκ, fun k => (hcj k).contDiffOn, ?_, ?_, ?_⟩
  · intro k x hx
    exact ge_of_tendsto (tj k x hx) ((hev x hx).mono fun n ⟨S, hxS, hB⟩ => hB.nonneg k x hxS)
  · intro k hk x hx
    exact le_of_tendsto_of_tendsto (tendsto_frameGradientSq hce (hcj k) hx)
      (((tj k x hx).const_mul 4).mul (tj (k + 1) x hx))
      ((hev x hx).mono fun n ⟨S, hxS, hB⟩ => hB.frameGradientSq_le k hk x hxS)
  · intro k hk ε hε x hx t ht hjt
    have key : ∀ η > (0 : ℝ),
        (2 - ε) * j' (k + 1) x - C k ε * (t + η) ^ (2 * k + 6) ≤ frameSumSecondDeriv e' (j' k) x := by
      intro η hη
      have hlt : ∀ i ≤ k, j' i x < (t + η) ^ (2 * i + 4) := fun i hi =>
        (hjt i hi).trans_lt (pow_lt_pow_left₀ (by linarith) (hκ.trans ht) (by omega))
      have hev2 : ∀ᶠ n in (l : Filter ι), ∀ i ∈ Finset.range (k + 1),
          j n i x < (t + η) ^ (2 * i + 4) := by
        rw [Filter.eventually_all_finset]
        intro i hi
        exact (tj i x hx).eventually
          (gt_mem_nhds (hlt i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))))
      refine le_of_tendsto_of_tendsto (((tj (k + 1) x hx).const_mul (2 - ε)).sub_const _)
        (tlap k x hx) ?_
      filter_upwards [hev x hx, hev2] with n hn h2
      obtain ⟨S, hxS, hB⟩ := hn
      exact hB.le_frameSumSecondDeriv k hk ε hε x hxS (t + η) (by linarith) fun i hi =>
        (h2 i (Finset.mem_range.2 (by omega))).le
    have hc : Tendsto (fun η : ℝ => (2 - ε) * j' (k + 1) x - C k ε * (t + η) ^ (2 * k + 6))
        (𝓝[>] 0) (𝓝 ((2 - ε) * j' (k + 1) x - C k ε * t ^ (2 * k + 6))) := by
      have hcont : Continuous
          (fun η : ℝ => (2 - ε) * j' (k + 1) x - C k ε * (t + η) ^ (2 * k + 6)) := by fun_prop
      have h0 := hcont.tendsto 0
      simp only [add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto hc (eventually_nhdsWithin_of_forall fun η hη => key η hη)

end JetDensityInequalityLimit
open JetDensityInequalityLimit

theorem jetInequalitiesRestrictLocalLimit [Fact TendstoSmoothLocallyProperties] : JetInequalitiesRestrictLocalLimit := fun _ _ _ _ _ _ =>
  ⟨fun h _ hU' ho _ hN _ hκ => jetDensityInequalities_mono h hU' ho hN hκ, fun hκ h => jetDensityInequalities_of_local hκ h,
   fun _ l e j hκ he' hce hcj hloc => jetDensityInequalities_of_tendstoSmoothLocally l e j hκ he' hce hcj hloc⟩

instance instFactJetInequalitiesRestrictLocalLimit [Fact TendstoSmoothLocallyProperties] : Fact JetInequalitiesRestrictLocalLimit := ⟨jetInequalitiesRestrictLocalLimit⟩

end MonopoleEquations
