import FourManifoldQuotient.EtaleQuotientGluing.EtaleEquivalenceQuotient
import Mathlib.Topology.MetricSpace.Contracting

open scoped Manifold ContDiff Topology
open Set Metric Filter Function

namespace FourManifoldQuotient

namespace LocalDiffeomorphCriterion

theorem isLocalDiffeomorphAt_of_contDiffOn_inverse {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (g : F → E) (U : Set E) (W : Set F)
    (x : E) (hU : IsOpen U) (hW : IsOpen W) (hx : x ∈ U) (hfx : f x ∈ W)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g W)
    (hgf : ∀ y ∈ U, g (f y) = y) (hfg : ∀ y ∈ W, f (g y) = y) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := by
  let e : PartialEquiv E F :=
    { toFun := f
      invFun := g
      source := U ∩ f ⁻¹' W
      target := W ∩ g ⁻¹' U
      map_source' := fun y hy => ⟨hy.2, by simp only [mem_preimage, hgf y hy.1]; exact hy.1⟩
      map_target' := fun y hy => ⟨hy.2, by simp only [mem_preimage, hfg y hy.1]; exact hy.1⟩
      left_inv' := fun y hy => hgf y hy.1
      right_inv' := fun y hy => hfg y hy.1 }
  let Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞ :=
    { toPartialEquiv := e
      open_source := hf.continuousOn.isOpen_inter_preimage hU hW
      open_target := hg.continuousOn.isOpen_inter_preimage hW hU
      contMDiffOn_toFun := (contMDiffOn_iff_contDiffOn.mpr hf).mono inter_subset_left
      contMDiffOn_invFun := (contMDiffOn_iff_contDiffOn.mpr hg).mono inter_subset_left }
  exact ⟨Φ, ⟨hx, hfx⟩, fun _ _ => rfl⟩

theorem isLocalDiffeomorphAt_of_bijective_fderiv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (φ : E → F) (u : E)
    (hev : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ ∞ φ v) (hb : Function.Bijective (fderiv ℝ φ u)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ φ u := by
  have hu : ContDiffAt ℝ ∞ φ u := hev.self_of_nhds
  let e0 : E ≃L[ℝ] F :=
    (LinearEquiv.ofBijective (fderiv ℝ φ u : E →ₗ[ℝ] F) hb).toContinuousLinearEquiv
  have he0 : (e0 : E →L[ℝ] F) = fderiv ℝ φ u := by ext; rfl
  have hd : HasFDerivAt φ (e0 : E →L[ℝ] F) u := by
    rw [he0]; exact (hu.differentiableAt (by simp)).hasFDerivAt
  let Φ := hu.toOpenPartialHomeomorph φ hd (by simp)
  have hsrc : u ∈ Φ.source := hu.mem_toOpenPartialHomeomorph_source hd (by simp)
  have htgt : φ u ∈ Φ.target := hu.image_mem_toOpenPartialHomeomorph_target hd (by simp)
  have hS : {v | ContDiffAt ℝ ∞ φ v ∧ ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = fderiv ℝ φ v} ∈ 𝓝 u := by
    have hc : ContinuousAt (fderiv ℝ φ) u :=
      (hu.fderiv_right (m := 0) (by simp)).continuousAt
    have h2 : fderiv ℝ φ ⁻¹' range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F) ∈ 𝓝 u := by
      apply hc.preimage_mem_nhds
      rw [← he0]; exact e0.nhds
    filter_upwards [hev, h2] with v hv1 hv2
    obtain ⟨e, he⟩ := hv2
    exact ⟨hv1, e, he⟩
  obtain ⟨O, hOS, hO, huO⟩ := _root_.mem_nhds_iff.mp hS
  refine isLocalDiffeomorphAt_of_contDiffOn_inverse φ Φ.symm (Φ.source ∩ O) (Φ.target ∩ Φ.symm ⁻¹' O) u (Φ.open_source.inter hO)
    (Φ.isOpen_inter_preimage_symm hO) ⟨hsrc, huO⟩ ⟨htgt, ?_⟩ ?_ ?_ ?_ ?_
  · show Φ.symm (Φ u) ∈ O
    rw [Φ.left_inv hsrc]; exact huO
  · exact fun y hy => ((hOS hy.2).1).contDiffWithinAt
  · intro y hy
    obtain ⟨e, he⟩ := (hOS hy.2).2
    have hc : ContDiffAt ℝ ∞ φ (Φ.symm y) := (hOS hy.2).1
    have hd' : HasFDerivAt Φ (e : E →L[ℝ] F) (Φ.symm y) := by
      rw [he]; exact (hc.differentiableAt (by simp)).hasFDerivAt
    exact (Φ.contDiffAt_symm hy.1 hd' hc).contDiffWithinAt
  · exact fun y hy => Φ.left_inv hy.1
  · exact fun y hy => Φ.right_inv hy.1

theorem isSmoothLocalDiffeomorphAt_of_leftInverse (φ ψ : ComplexTwoSpace → ComplexTwoSpace) (u : ComplexTwoSpace) (h1 : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ ∞ φ v ∧ ψ (φ v) = v)
    (h2 : ∀ᶠ v in 𝓝 (φ u), ContDiffAt ℝ ∞ ψ v) : IsSmoothLocalDiffeomorphAt φ u := by
  apply isLocalDiffeomorphAt_of_bijective_fderiv φ u (h1.mono fun v hv => hv.1)
  have hφ := h1.self_of_nhds.1
  have hψ := h2.self_of_nhds
  have hcomp : HasFDerivAt (ψ ∘ φ) ((fderiv ℝ ψ (φ u)).comp (fderiv ℝ φ u)) u :=
    (hψ.differentiableAt (by simp)).hasFDerivAt.comp u (hφ.differentiableAt (by simp)).hasFDerivAt
  have hid : HasFDerivAt (ψ ∘ φ) (ContinuousLinearMap.id ℝ ComplexTwoSpace) u :=
    (hasFDerivAt_id u).congr_of_eventuallyEq (h1.mono fun v hv => hv.2)
  have heq := hcomp.unique hid
  have hinj : Injective (fderiv ℝ φ u) := by
    intro a b hab
    have ha := DFunLike.congr_fun heq a
    have hb := DFunLike.congr_fun heq b
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [← ha, ← hb, hab]
  exact ⟨hinj, LinearMap.injective_iff_surjective (f := (fderiv ℝ φ u : ComplexTwoSpace →ₗ[ℝ] ComplexTwoSpace)).mp hinj⟩

theorem shear_injective (k : ℂ → ℂ) (L : NNReal) (hk : LipschitzWith L k) (z : ℂ) (hz : ‖z‖ * L < 1)
    (a b : ℂ) (h : a + z * k a = b + z * k b) : a = b := by
  have h1 : a - b = z * (k b - k a) := by linear_combination h
  have h3 : ‖k b - k a‖ ≤ L * ‖a - b‖ := by
    have := hk.dist_le_mul b a
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev b a] at this; exact this
  have h2 : ‖a - b‖ ≤ ‖z‖ * L * ‖a - b‖ := by
    calc ‖a - b‖ = ‖z‖ * ‖k b - k a‖ := by rw [h1, norm_mul]
      _ ≤ ‖z‖ * (L * ‖a - b‖) := by gcongr
      _ = ‖z‖ * L * ‖a - b‖ := by ring
  have h4 : ‖a - b‖ = 0 := by
    by_contra hne
    have hp : 0 < ‖a - b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp h4)

theorem shear_surjective (k : ℂ → ℂ) (L : NNReal) (hk : LipschitzWith L k) (z : ℂ) (hz : ‖z‖ * L < 1)
    (c : ℂ) : ∃ w, w + z * k w = c := by
  let K : NNReal := ‖z‖₊ * L
  have hK : K < 1 := by rw [← NNReal.coe_lt_coe]; simpa [K] using hz
  let f : ℂ → ℂ := fun w => c - z * k w
  have hf : ContractingWith K f := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    have := hk.dist_le_mul a b
    rw [dist_eq_norm] at this ⊢
    rw [show f a - f b = z * (k b - k a) by simp only [f]; ring, norm_mul, norm_sub_rev]
    calc ‖z‖ * ‖k a - k b‖ ≤ ‖z‖ * (L * dist a b) := by gcongr
      _ = (K : ℝ) * dist a b := by simp [K]; ring
  refine ⟨ContractingWith.fixedPoint f hf, ?_⟩
  have := hf.fixedPoint_isFixedPt
  simp only [IsFixedPt, f] at this
  linear_combination -this

noncomputable def shearInverse (k : ℂ → ℂ) (p : ComplexTwoSpace) : ℂ := Classical.epsilon fun w => w + p.1 * k w = p.2

theorem shearInverse_add_mul (k : ℂ → ℂ) (L : NNReal) (hk : LipschitzWith L k) (z c : ℂ) (hz : ‖z‖ * L < 1) :
    shearInverse k (z, c) + z * k (shearInverse k (z, c)) = c :=
  Classical.epsilon_spec (p := fun w => w + z * k w = c) (shear_surjective k L hk z hz c)

theorem shearInverse_eq_of_add_mul_eq (k : ℂ → ℂ) (L : NNReal) (hk : LipschitzWith L k) (z c w : ℂ) (hz : ‖z‖ * L < 1)
    (h : w + z * k w = c) : shearInverse k (z, c) = w :=
  shear_injective k L hk z hz _ _ ((shearInverse_add_mul k L hk z c hz).trans h.symm)

theorem exists_contDiffAt_rightInverse_of_injective_fderiv (φ : ComplexTwoSpace → ComplexTwoSpace) (p : ComplexTwoSpace) (hφ : ContDiffAt ℝ ∞ φ p) (hinj : Injective (fderiv ℝ φ p)) :
    ∃ h : ComplexTwoSpace → ComplexTwoSpace, ContDiffAt ℝ ∞ h (φ p) ∧ ∀ᶠ y in 𝓝 (φ p), φ (h y) = y := by
  have hs := LinearMap.injective_iff_surjective (f := (fderiv ℝ φ p : ComplexTwoSpace →ₗ[ℝ] ComplexTwoSpace)).mp hinj
  let e0 : ComplexTwoSpace ≃L[ℝ] ComplexTwoSpace :=
    (LinearEquiv.ofBijective (fderiv ℝ φ p : ComplexTwoSpace →ₗ[ℝ] ComplexTwoSpace) ⟨hinj, hs⟩).toContinuousLinearEquiv
  have he0 : (e0 : ComplexTwoSpace →L[ℝ] ComplexTwoSpace) = fderiv ℝ φ p := ContinuousLinearMap.ext fun _ => rfl
  have hd : HasFDerivAt φ (e0 : ComplexTwoSpace →L[ℝ] ComplexTwoSpace) p := by
    rw [he0]; exact (hφ.differentiableAt (by simp)).hasFDerivAt
  exact ⟨hφ.localInverse hd (by simp), hφ.to_localInverse hd (by simp),
    (hφ.hasStrictFDerivAt' hd (by simp)).eventually_right_inverse⟩

theorem injective_fderiv_shear (k : ℂ → ℂ) (L : NNReal) (hk : ContDiff ℝ ∞ k) (hL : LipschitzWith L k)
    (p : ComplexTwoSpace) (hz : ‖p.1‖ * L < 1) :
    Injective (fderiv ℝ (fun q : ComplexTwoSpace => (q.1, q.2 + q.1 * k q.2)) p) := by
  have hk' : HasFDerivAt k (fderiv ℝ k p.2) p.2 := (hk.differentiable (by simp) p.2).hasFDerivAt
  have hD := (hasFDerivAt_fst (p := p)).prodMk ((hasFDerivAt_snd (p := p)).fun_add
    ((hasFDerivAt_fst (p := p)).fun_mul (hk'.comp p (hasFDerivAt_snd (p := p)))))
  have hD' : HasFDerivAt (fun q : ComplexTwoSpace => (q.1, q.2 + q.1 * k q.2)) _ p := hD
  rw [hD'.fderiv]
  rw [injective_iff_map_eq_zero]
  intro v hv
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hv
  obtain ⟨h1, h2⟩ := hv
  rw [h1, mul_zero, add_zero] at h2
  have hT : ‖fderiv ℝ k p.2 v.2‖ ≤ L * ‖v.2‖ :=
    ((fderiv ℝ k p.2).le_opNorm v.2).trans (by gcongr; exact norm_fderiv_le_of_lipschitz ℝ hL)
  have h3 : v.2 = -(p.1 * fderiv ℝ k p.2 v.2) := by linear_combination h2
  have h4 : ‖v.2‖ ≤ ‖p.1‖ * L * ‖v.2‖ := by
    calc ‖v.2‖ = ‖-(p.1 * fderiv ℝ k p.2 v.2)‖ := congrArg _ h3
      _ = ‖p.1‖ * ‖fderiv ℝ k p.2 v.2‖ := by rw [norm_neg, norm_mul]
      _ ≤ ‖p.1‖ * (L * ‖v.2‖) := by gcongr
      _ = ‖p.1‖ * L * ‖v.2‖ := by ring
  have h5 : ‖v.2‖ = 0 := by
    by_contra hne
    have hp : 0 < ‖v.2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith
  exact Prod.ext h1 (norm_eq_zero.mp h5)

theorem exists_contDiffAt_inverse_of_shear (k : ℂ → ℂ) (L : NNReal) (hk : ContDiff ℝ ∞ k) (hL : LipschitzWith L k) :
    ∃ g : ComplexTwoSpace → ℂ, (∀ z w : ℂ, ‖z‖ * L < 1 → g (z, w + z * k w) = w ∧
      g (z, w) + z * k (g (z, w)) = w ∧ ContDiffAt ℝ ∞ g (z, w)) := by
  refine ⟨shearInverse k, fun z w hz => ⟨shearInverse_eq_of_add_mul_eq k L hL z _ w hz rfl, shearInverse_add_mul k L hL z w hz, ?_⟩⟩
  let Ψ : ComplexTwoSpace → ComplexTwoSpace := fun q => (q.1, q.2 + q.1 * k q.2)
  have hΨ : ContDiff ℝ ∞ Ψ :=
    contDiff_fst.prodMk (contDiff_snd.add (contDiff_fst.mul (hk.comp contDiff_snd)))
  have hp : Ψ (z, shearInverse k (z, w)) = (z, w) := by
    simp only [Ψ, shearInverse_add_mul k L hL z w hz]
  obtain ⟨h, hh, hev⟩ := exists_contDiffAt_rightInverse_of_injective_fderiv Ψ (z, shearInverse k (z, w)) hΨ.contDiffAt
    (injective_fderiv_shear k L hk hL (z, shearInverse k (z, w)) hz)
  rw [hp] at hh hev
  have hopen : ∀ᶠ y in 𝓝 ((z, w) : ComplexTwoSpace), ‖y.1‖ * L < 1 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds hz
  have heq : shearInverse k =ᶠ[𝓝 ((z, w) : ComplexTwoSpace)] fun y => (h y).2 := by
    filter_upwards [hev, hopen] with y hy1 hy2
    have e := hy1
    simp only [Ψ, Prod.ext_iff] at e
    obtain ⟨e1, e2⟩ := e
    rw [e1] at e2
    exact shearInverse_eq_of_add_mul_eq k L hL y.1 y.2 (h y).2 hy2 e2
  exact (contDiffAt_snd.comp _ hh).congr_of_eventuallyEq heq

end LocalDiffeomorphCriterion

open LocalDiffeomorphCriterion in
theorem localDiffeomorphCriteria_holds : LocalDiffeomorphCriteria :=
  ⟨fun _ _ _ _ _ _ _ _ φ u hev hb => isLocalDiffeomorphAt_of_bijective_fderiv φ u hev hb, isSmoothLocalDiffeomorphAt_of_leftInverse, exists_contDiffAt_inverse_of_shear⟩

instance instFactLocalDiffeomorphCriteria : Fact LocalDiffeomorphCriteria := ⟨localDiffeomorphCriteria_holds⟩

end FourManifoldQuotient
