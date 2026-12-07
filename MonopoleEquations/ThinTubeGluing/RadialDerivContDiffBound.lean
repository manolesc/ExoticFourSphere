import MonopoleEquations.ThinTubeGluing.UPlaneProjection
open scoped ContDiff Topology RealInnerProductSpace
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NormalFormSliceJets
open RadialGaugeUniformBounds

section
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem fderiv_eq_of_radialDeriv_add_smul_eq {U : Set RealFourSpace} {u G : RealFourSpace → W} {c : ℝ} (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (he : ∀ x ∈ U, fderiv ℝ u x (uPlaneProjection x) + c • u x = G x) {x : RealFourSpace} (hx : x ∈ U) (k : RealFourSpace) :
    fderiv ℝ G x k = fderiv ℝ (fderiv ℝ u) x k (uPlaneProjection x) + fderiv ℝ u x (uPlaneProjection k) +
      c • fderiv ℝ u x k := by
  have hua : ContDiffAt ℝ ∞ u x := hu.contDiffAt (hU.mem_nhds hx)
  have hv : ContDiffAt ℝ ∞ (fderiv ℝ u) x := hua.fderiv_right (m := ∞) (by simp)
  have hvd : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
    (hv.differentiableAt (by simp)).hasFDerivAt
  have hud : HasFDerivAt u (fderiv ℝ u x) x := (hua.differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (fun y => fderiv ℝ u y (uPlaneProjection y) + c • u y)
      ((fderiv ℝ u x).comp uPlaneProjection + (fderiv ℝ (fderiv ℝ u) x).flip (uPlaneProjection x) + c • fderiv ℝ u x) x :=
    (hvd.clm_apply uPlaneProjection.hasFDerivAt).add (hud.const_smul c)
  have hGe : G =ᶠ[𝓝 x] fun y => fderiv ℝ u y (uPlaneProjection y) + c • u y := by
    filter_upwards [hU.mem_nhds hx] with y hy using (he y hy).symm
  rw [hGe.fderiv_eq, h1.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.smul_apply]
  abel

theorem fderiv_fderiv_symm {U : Set RealFourSpace} {u : RealFourSpace → W} (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) {x : RealFourSpace}
    (hx : x ∈ U) (v w : RealFourSpace) : fderiv ℝ (fderiv ℝ u) x v w = fderiv ℝ (fderiv ℝ u) x w v := by
  have hua : ContDiffAt ℝ ∞ u x := hu.contDiffAt (hU.mem_nhds hx)
  exact hua.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) v w

theorem fderiv_precompCLM_fderiv {U : Set RealFourSpace} {u : RealFourSpace → W} (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) {x : RealFourSpace}
    (hx : x ∈ U) (π : RealFourSpace →L[ℝ] RealFourSpace) :
    fderiv ℝ (fun y => precompCLM π (fderiv ℝ u y)) x = (precompCLM π).comp (fderiv ℝ (fderiv ℝ u) x) := by
  have hua : ContDiffAt ℝ ∞ u x := hu.contDiffAt (hU.mem_nhds hx)
  have hv : ContDiffAt ℝ ∞ (fderiv ℝ u) x := hua.fderiv_right (m := ∞) (by simp)
  exact ((precompCLM π).hasFDerivAt.comp x (hv.differentiableAt (by simp)).hasFDerivAt).fderiv

theorem radialDeriv_uPlane_fderiv_add_smul_eq {U : Set RealFourSpace} {u G : RealFourSpace → W} {c : ℝ} (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (he : ∀ x ∈ U, fderiv ℝ u x (uPlaneProjection x) + c • u x = G x) : ∀ x ∈ U,
    fderiv ℝ (fun y => precompCLM uPlaneProjection (fderiv ℝ u y)) x (uPlaneProjection x) + (c + 1) • precompCLM uPlaneProjection (fderiv ℝ u x) =
      precompCLM uPlaneProjection (fderiv ℝ G x) := by
  intro x hx
  rw [fderiv_precompCLM_fderiv hU hu hx]
  ext h
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, precompCLM_apply,
    ContinuousLinearMap.smul_apply]
  rw [fderiv_eq_of_radialDeriv_add_smul_eq hU hu he hx (uPlaneProjection h), uPlaneProjection_uPlaneProjection, fderiv_fderiv_symm hU hu hx (uPlaneProjection h) (uPlaneProjection x), add_smul, one_smul]
  abel

theorem radialDeriv_complement_fderiv_add_smul_eq {U : Set RealFourSpace} {u G : RealFourSpace → W} {c : ℝ} (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (he : ∀ x ∈ U, fderiv ℝ u x (uPlaneProjection x) + c • u x = G x) : ∀ x ∈ U,
    fderiv ℝ (fun y => precompCLM uPlaneComplementProjection (fderiv ℝ u y)) x (uPlaneProjection x) + c • precompCLM uPlaneComplementProjection (fderiv ℝ u x) =
      precompCLM uPlaneComplementProjection (fderiv ℝ G x) := by
  intro x hx
  rw [fderiv_precompCLM_fderiv hU hu hx]
  ext h
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, precompCLM_apply,
    ContinuousLinearMap.smul_apply]
  rw [fderiv_eq_of_radialDeriv_add_smul_eq hU hu he hx (uPlaneComplementProjection h), uPlaneProjection_uPlaneComplementProjection, map_zero, add_zero,
    fderiv_fderiv_symm hU hu hx (uPlaneComplementProjection h) (uPlaneProjection x)]

end

variable {ι : Type} {l : Filter ι}

theorem uniformContDiffBound_add {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {V : ι → Set RealFourSpace} {k : ℕ}
    {f g : ι → RealFourSpace → W} (hf : UniformContDiffBound l V k f) (hg : UniformContDiffBound l V k g) : UniformContDiffBound l V k fun n x => f n x + g n x :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace W W W l V).2.2.1 k f g hf hg

theorem uniformContDiffBound_uPlaneProjection {V : ι → Set RealFourSpace} {R : ℝ} (hV : ∀ᶠ n in l, IsOpen (V n) ∧ ∀ x ∈ V n, ‖uPlaneProjection x‖ ≤ R)
    (k : ℕ) : UniformContDiffBound l V k fun _ (x : RealFourSpace) => uPlaneProjection x := by
  have h0 : UniformContDiffBound l V 0 fun _ (x : RealFourSpace) => uPlaneProjection x := by
    refine ⟨R, ?_⟩
    filter_upwards [hV] with n hn
    refine ⟨hn.1, uPlaneProjection.contDiff.contDiffOn, fun j hj y hy => ?_⟩
    obtain rfl : j = 0 := by omega
    rw [norm_iteratedFDeriv_zero]; exact hn.2 y hy
  cases k with
  | zero => exact h0
  | succ k =>
    refine uniformContDiffBound_succ_iff.mpr ⟨h0, ?_⟩
    refine uniformContDiffBound_congr (uniformContDiffBound_const k uPlaneProjection (hV.mono fun _ h => h.1)) ?_
    exact Eventually.of_forall fun n x _ => uPlaneProjection.fderiv

theorem uniformContDiffBound_zero_of_radialDeriv_add_smul_eq {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {V : ι → Set RealFourSpace}
    {u G : ι → RealFourSpace → W} {c : ℝ} (hc : 1 ≤ c)
    (hev : ∀ᶠ n in l, IsOpen (V n) ∧ IsPartiallyStarShaped (V n) ∧ ContDiffOn ℝ ∞ (u n) (V n) ∧
      ∀ x ∈ V n, fderiv ℝ (u n) x (uPlaneProjection x) + c • u n x = G n x)
    (hG : UniformContDiffBound l V 0 G) : UniformContDiffBound l V 0 u := by
  obtain ⟨C, hC⟩ := hG
  refine ⟨C, ?_⟩
  filter_upwards [hev, hC] with n hn hn'
  refine ⟨hn.1, hn.2.2.1, fun j hj y hy => ?_⟩
  obtain rfl : j = 0 := by omega
  rw [norm_iteratedFDeriv_zero]
  exact norm_le_of_radialDeriv_add_smul_eq hc hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
    (fun z hz => by simpa using hn'.2.2 0 le_rfl z hz) y hy

theorem uniformContDiffBound_of_radialDeriv_add_smul_eq (k : ℕ) : ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (V : ι → Set RealFourSpace)
    (u G : ι → RealFourSpace → W) (c : ℝ), 1 ≤ c →
    (∀ᶠ n in l, IsOpen (V n) ∧ IsPartiallyStarShaped (V n) ∧ ContDiffOn ℝ ∞ (u n) (V n) ∧
      ∀ x ∈ V n, fderiv ℝ (u n) x (uPlaneProjection x) + c • u n x = G n x) →
    UniformContDiffBound l V k G → UniformContDiffBound l V k u := by
  induction k with
  | zero => intro W _ _ V u G c hc hev hG; exact uniformContDiffBound_zero_of_radialDeriv_add_smul_eq hc hev hG
  | succ k ih =>
    intro W _ _ V u G c hc hev hG
    have hG' := uniformContDiffBound_succ_iff.mp hG
    have hsm : ∀ (π : RealFourSpace →L[ℝ] RealFourSpace), ∀ᶠ n in l,
        ContDiffOn ℝ ∞ (fun y => precompCLM π (fderiv ℝ (u n) y)) (V n) := fun π => by
      filter_upwards [hev] with n hn
      exact (precompCLM π).contDiff.comp_contDiffOn (hn.2.2.1.fderiv_of_isOpen (m := ∞) hn.1 (by simp))
    have h1 : UniformContDiffBound l V k fun n y => precompCLM uPlaneProjection (fderiv ℝ (u n) y) := by
      have hh := ih (RealFourSpace →L[ℝ] W) V (fun n y => precompCLM uPlaneProjection (fderiv ℝ (u n) y))
        (fun n y => precompCLM uPlaneProjection (fderiv ℝ (G n) y)) (c + 1) (by linarith)
      refine hh ?_ (uniformContDiffBound_continuousLinearMap_comp (W := RealFourSpace →L[ℝ] W) (W' := RealFourSpace →L[ℝ] W) (precompCLM uPlaneProjection) hG'.2)
      filter_upwards [hev, hsm uPlaneProjection] with n hn hs
      exact ⟨hn.1, hn.2.1, hs, radialDeriv_uPlane_fderiv_add_smul_eq hn.1 hn.2.2.1 hn.2.2.2⟩
    have h2 : UniformContDiffBound l V k fun n y => precompCLM uPlaneComplementProjection (fderiv ℝ (u n) y) := by
      have hh := ih (RealFourSpace →L[ℝ] W) V (fun n y => precompCLM uPlaneComplementProjection (fderiv ℝ (u n) y))
        (fun n y => precompCLM uPlaneComplementProjection (fderiv ℝ (G n) y)) c hc
      refine hh ?_ (uniformContDiffBound_continuousLinearMap_comp (W := RealFourSpace →L[ℝ] W) (W' := RealFourSpace →L[ℝ] W) (precompCLM uPlaneComplementProjection) hG'.2)
      filter_upwards [hev, hsm uPlaneComplementProjection] with n hn hs
      exact ⟨hn.1, hn.2.1, hs, radialDeriv_complement_fderiv_add_smul_eq hn.1 hn.2.2.1 hn.2.2.2⟩
    refine uniformContDiffBound_succ_iff.mpr ⟨uniformContDiffBound_zero_of_radialDeriv_add_smul_eq hc hev hG'.1, ?_⟩
    exact uniformContDiffBound_congr (uniformContDiffBound_add h1 h2) (Eventually.of_forall fun n y _ => eq_precompCLM_add_precompCLM _)

theorem uniformContDiffBound_zero_of_radialDeriv_eq {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {V : ι → Set RealFourSpace}
    {f : ι → RealFourSpace → W} {Gt : ι → RealFourSpace → (RealFourSpace →L[ℝ] W)} {w₀ : RealFourSpace} {R : ℝ} (hw : uPlaneProjection w₀ = w₀)
    (hev : ∀ᶠ n in l, IsOpen (V n) ∧ IsPartiallyStarShaped (V n) ∧ (∀ x ∈ V n, basePointShift w₀ x ∈ V n ∧ ‖uPlaneProjection x‖ ≤ R) ∧
      ContDiffOn ℝ ∞ (f n) (V n) ∧ ∀ x ∈ V n, fderiv ℝ (f n) x (uPlaneProjection x) = Gt n x (uPlaneProjection x))
    (hG : UniformContDiffBound l V 0 Gt) (hd : UniformContDiffBound l V 0 fun n x => f n (basePointShift w₀ x)) : UniformContDiffBound l V 0 f := by
  obtain ⟨C₁, hC₁⟩ := hG
  obtain ⟨C₂, hC₂⟩ := hd
  refine ⟨C₂ + 2 * (C₁ * R), ?_⟩
  filter_upwards [hev, hC₁, hC₂] with n hn h1 h2
  obtain ⟨hO, hS, hP, hf, he⟩ := hn
  refine ⟨hO, hf, fun j hj y hy => ?_⟩
  obtain rfl : j = 0 := by omega
  rw [norm_iteratedFDeriv_zero]
  have hGb : ∀ z ∈ V n, ‖Gt n z‖ ≤ C₁ := fun z hz => by simpa using h1.2.2 0 le_rfl z hz
  have hb := norm_sub_le_of_radialDeriv_eq hO hS hf he hGb
  have hy' := hP y hy
  have e1 := hb y hy
  have e2 := hb _ hy'.1
  have e3 : ‖f n (basePointShift w₀ y)‖ ≤ C₂ := by simpa using h2.2.2 0 le_rfl y hy
  have hq : basePointShift w₀ y - uPlaneProjection (basePointShift w₀ y) = y - uPlaneProjection y := by
    simp only [basePointShift, map_add, map_sub, uPlaneProjection_uPlaneProjection, hw]; abel
  rw [hq] at e2
  have hR1 : ‖uPlaneProjection y‖ ≤ R := hy'.2
  have hR2 : ‖uPlaneProjection (basePointShift w₀ y)‖ ≤ R := (hP _ hy'.1).2
  have hC1 : 0 ≤ C₁ := (norm_nonneg _).trans (hGb y hy)
  have e1' := e1.trans (mul_le_mul_of_nonneg_left hR1 hC1)
  have e2' := e2.trans (mul_le_mul_of_nonneg_left hR2 hC1)
  have k1 := norm_sub_le (f n (basePointShift w₀ y) + (f n y - f n (y - uPlaneProjection y)))
    (f n (basePointShift w₀ y) - f n (y - uPlaneProjection y))
  have k2 := norm_add_le (f n (basePointShift w₀ y)) (f n y - f n (y - uPlaneProjection y))
  have k3 : f n (basePointShift w₀ y) + (f n y - f n (y - uPlaneProjection y)) - (f n (basePointShift w₀ y) - f n (y - uPlaneProjection y)) =
      f n y := by abel
  rw [k3] at k1
  linarith

theorem fderiv_comp_basePointShift {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set RealFourSpace} {f : RealFourSpace → W}
    {w₀ x : RealFourSpace} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : basePointShift w₀ x ∈ U) :
    fderiv ℝ (fun y => f (basePointShift w₀ y)) x = precompCLM uPlaneComplementProjection (fderiv ℝ f (basePointShift w₀ x)) := by
  have hd : DifferentiableAt ℝ f (basePointShift w₀ x) :=
    ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
  have hP : HasFDerivAt (basePointShift w₀) uPlaneComplementProjection x := by
    refine ((uPlaneComplementProjection.hasFDerivAt (x := x)).const_add w₀).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun y => by simp [basePointShift, uPlaneComplementProjection_apply]
  exact (hd.hasFDerivAt.comp x hP).fderiv

theorem uniformContDiffBound_of_radialDeriv_eq (k : ℕ) : ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (V : ι → Set RealFourSpace)
    (f : ι → RealFourSpace → W) (Gt : ι → RealFourSpace → (RealFourSpace →L[ℝ] W)) (w₀ : RealFourSpace) (R : ℝ), uPlaneProjection w₀ = w₀ →
    (∀ᶠ n in l, IsOpen (V n) ∧ IsPartiallyStarShaped (V n) ∧ (∀ x ∈ V n, basePointShift w₀ x ∈ V n ∧ ‖uPlaneProjection x‖ ≤ R) ∧
      ContDiffOn ℝ ∞ (f n) (V n) ∧ ∀ x ∈ V n, fderiv ℝ (f n) x (uPlaneProjection x) = Gt n x (uPlaneProjection x)) →
    UniformContDiffBound l V k Gt → UniformContDiffBound l V k (fun n x => f n (basePointShift w₀ x)) → UniformContDiffBound l V k f := by
  induction k with
  | zero => intro W _ _ V f Gt w₀ R hw hev hG hd; exact uniformContDiffBound_zero_of_radialDeriv_eq hw hev hG hd
  | succ k ih =>
    intro W _ _ V f Gt w₀ R hw hev hG hd
    have hG' := uniformContDiffBound_succ_iff.mp hG
    have hd' := uniformContDiffBound_succ_iff.mp hd
    have hR : ∀ᶠ n in l, IsOpen (V n) ∧ ∀ x ∈ V n, ‖uPlaneProjection x‖ ≤ R :=
      hev.mono fun _ h => ⟨h.1, fun x hx => (h.2.2.1 x hx).2⟩
    have hg : UniformContDiffBound l V (k + 1) fun n y => Gt n y (uPlaneProjection y) :=
      uniformContDiffBound_bilinear (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] W)) hG (uniformContDiffBound_uPlaneProjection hR (k + 1))
    have hg' := (uniformContDiffBound_succ_iff.mp hg).2
    obtain ⟨_, hGC⟩ := hG
    have hsm : ∀ (π : RealFourSpace →L[ℝ] RealFourSpace), ∀ᶠ n in l,
        ContDiffOn ℝ ∞ (fun y => precompCLM π (fderiv ℝ (f n) y)) (V n) := fun π => by
      filter_upwards [hev] with n hn
      exact (precompCLM π).contDiff.comp_contDiffOn (hn.2.2.2.1.fderiv_of_isOpen (m := ∞) hn.1 (by simp))
    have he0 : ∀ᶠ n in l, ∀ x ∈ V n, fderiv ℝ (f n) x (uPlaneProjection x) + (0 : ℝ) • f n x =
        Gt n x (uPlaneProjection x) := by
      filter_upwards [hev] with n hn x hx
      rw [zero_smul, add_zero]; exact hn.2.2.2.2 x hx
    have h1 : UniformContDiffBound l V k fun n y => precompCLM uPlaneProjection (fderiv ℝ (f n) y) := by
      have hh := uniformContDiffBound_of_radialDeriv_add_smul_eq (l := l) k (RealFourSpace →L[ℝ] W) V (fun n y => precompCLM uPlaneProjection (fderiv ℝ (f n) y))
        (fun n y => precompCLM uPlaneProjection (fderiv ℝ (fun y => Gt n y (uPlaneProjection y)) y)) 1 le_rfl
      refine hh ?_ (uniformContDiffBound_continuousLinearMap_comp (W := RealFourSpace →L[ℝ] W) (W' := RealFourSpace →L[ℝ] W) (precompCLM uPlaneProjection) hg')
      filter_upwards [hev, hsm uPlaneProjection, he0] with n hn hs he
      refine ⟨hn.1, hn.2.1, hs, fun x hx => ?_⟩
      have := radialDeriv_uPlane_fderiv_add_smul_eq hn.1 hn.2.2.2.1 he x hx
      rwa [zero_add] at this
    have h2 : UniformContDiffBound l V k fun n y => precompCLM uPlaneComplementProjection (fderiv ℝ (f n) y) := by
      have hh := ih (RealFourSpace →L[ℝ] W) V (fun n y => precompCLM uPlaneComplementProjection (fderiv ℝ (f n) y))
        (fun n y => flipCLM (precompCLM uPlaneComplementProjection (fderiv ℝ (Gt n) y))) w₀ R hw
      have hL : UniformContDiffBound l V k fun n y => flipCLM (precompCLM uPlaneComplementProjection (fderiv ℝ (Gt n) y)) :=
        uniformContDiffBound_continuousLinearMap_comp (W := RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] W) (W' := RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] W)
          ((flipCLM (W := W)).comp (precompCLM uPlaneComplementProjection)) hG'.2
      refine hh ?_ hL ?_
      · filter_upwards [hev, hsm uPlaneComplementProjection, he0, hGC] with n hn hs he hGn
        refine ⟨hn.1, hn.2.1, hn.2.2.1, hs, fun x hx => ?_⟩
        have h3 := radialDeriv_complement_fderiv_add_smul_eq hn.1 hn.2.2.2.1 he x hx
        rw [zero_smul, add_zero] at h3
        rw [h3]
        have hGd : DifferentiableAt ℝ (Gt n) x :=
          ((hGn.2.1.contDiffAt (hn.1.mem_nhds hx)).differentiableAt (by simp))
        have hgd : HasFDerivAt (fun y => Gt n y (uPlaneProjection y))
            ((Gt n x).comp uPlaneProjection + (fderiv ℝ (Gt n) x).flip (uPlaneProjection x)) x :=
          hGd.hasFDerivAt.clm_apply uPlaneProjection.hasFDerivAt
        rw [hgd.fderiv]
        ext h
        simp [uPlaneProjection_uPlaneComplementProjection]
      · refine uniformContDiffBound_congr (uniformContDiffBound_continuousLinearMap_comp (W := RealFourSpace →L[ℝ] W) (W' := RealFourSpace →L[ℝ] W) (ContinuousLinearMap.id ℝ _) hd'.2) ?_
        filter_upwards [hev] with n hn x hx
        simp only [ContinuousLinearMap.id_apply]
        exact (fderiv_comp_basePointShift hn.1 hn.2.2.2.1 (hn.2.2.1 x hx).1).symm
    refine uniformContDiffBound_succ_iff.mpr ⟨uniformContDiffBound_zero_of_radialDeriv_eq hw hev (uniformContDiffBound_succ_iff.mp ⟨_, hGC⟩).1 hd'.1, ?_⟩
    exact uniformContDiffBound_congr (uniformContDiffBound_add h1 h2) (Eventually.of_forall fun n y _ => eq_precompCLM_add_precompCLM _)

end NormalFormSliceJets
end MonopoleEquations
