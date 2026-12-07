import MonopoleEquations.RoundFourSphere.ClutchedBundleStatements
import MonopoleEquations.RoundFourSphere.BilinearOrthonormalization
open scoped ContDiff Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace BilinearOrthonormalization

variable {X E E' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']

theorem exists_bilinear_orthonormal_spanning (b : E →L[ℝ] E →L[ℝ] ℝ) (hb : ∀ u w, b u w = b w u)
    (hpos : ∀ u, u ≠ 0 → 0 < b u u) (K : Submodule ℝ E) [FiniteDimensional ℝ K] :
    ∃ (m : ℕ) (kb : Fin m → K), (∀ i j, b (kb i) (kb j) = if i = j then 1 else 0) ∧
      Submodule.span ℝ (range kb) = ⊤ := by
  let bK : LinearMap.BilinForm ℝ K := (b.toLinearMap₁₂).compl₁₂ K.subtype K.subtype
  have hsym : bK.IsSymm := LinearMap.BilinForm.isSymm_def.2 fun x y => by simp [bK, hb]
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨w, hw⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := bK)
    (LinearMap.BilinForm.isSymm_iff.1 hsym)
  have hwp : ∀ i, 0 < b (w i) (w i) := fun i =>
    hpos _ (by simpa using w.ne_zero i)
  let kb : Fin _ → K := fun i => (√(b (w i) (w i)))⁻¹ • w i
  refine ⟨_, kb, fun i j => ?_, ?_⟩
  · simp only [kb, Submodule.coe_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h
      rw [if_pos rfl]
      have hp := hwp i
      have : (√(b (w i) (w i)))⁻¹ * ((√(b (w i) (w i)))⁻¹ * b (w i) (w i)) =
          b (w i) (w i) / (√(b (w i) (w i)) * √(b (w i) (w i))) := by field_simp
      rw [this, Real.mul_self_sqrt hp.le, div_self hp.ne']
    · rw [if_neg h]
      have : b (w i) (w j) = 0 := by
        have := hw h
        simpa [bK, LinearMap.IsOrtho] using this
      rw [this, mul_zero, mul_zero]
  · rw [eq_top_iff, ← w.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hs : (√(b (w i) (w i))) ≠ 0 := (Real.sqrt_pos.2 (hwp i)).ne'
    have : w i = √(b (w i) (w i)) • kb i := by
      simp only [kb, smul_smul, mul_inv_cancel₀ hs, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem exists_boundedDilation_orthonormal_kernel_frame (T₀ : E →L[ℝ] E') (B : X →L[ℝ] E →L[ℝ] E') (b : E →L[ℝ] E →L[ℝ] ℝ)
    (hT : Function.Surjective T₀) (hK : FiniteDimensional ℝ T₀.ker)
    (hb : ∀ u w, b u w = b w u) (hpos : ∀ u, u ≠ 0 → 0 < b u u) :
    ∃ (m : ℕ) (U : Set X) (e : X → Fin m → E) (C : NNReal), U ∈ 𝓝 (0 : X) ∧
      LipschitzOnWith C e U ∧ ∀ x ∈ U, (∀ i, (T₀ + B x) (e x i) = 0) ∧
        (∀ i j, b (e x i) (e x j) = if i = j then 1 else 0) ∧
        ∀ u, (T₀ + B x) u = 0 → u ∈ Submodule.span ℝ (range (e x)) := by
  set K := T₀.ker
  haveI : CompleteSpace K := FiniteDimensional.complete ℝ K
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional K
  obtain ⟨m, kb, hkb, hspan⟩ := exists_bilinear_orthonormal_spanning b hb hpos K
  let L : X →L[ℝ] E →L[ℝ] E' × K :=
    (ContinuousLinearMap.compL ℝ E E' (E' × K) (ContinuousLinearMap.inl ℝ E' K)).comp B
  let Φ : X → E →L[ℝ] E' × K := fun x => T₀.prod π + L x
  have hΦ : ∀ x u, Φ x u = (T₀ u + B x u, π u) := by
    intro x u; simp [Φ, L]
  have hΦs : ContDiff ℝ 1 Φ := contDiff_const.add L.contDiff
  have hinj : (Φ 0).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    replace hu : Φ 0 u = 0 := hu
    rw [hΦ, map_zero, ContinuousLinearMap.zero_apply, add_zero, Prod.mk_eq_zero] at hu
    have huK : u ∈ K := hu.1
    have := hπ ⟨u, huK⟩
    rw [hu.2] at this
    exact (congrArg Subtype.val this).symm
  have hsurj : (Φ 0).range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨y, k⟩
    obtain ⟨u, rfl⟩ := hT y
    have hk' : ((k : E) - (π u : E)) ∈ K := K.sub_mem k.2 (π u).2
    refine ⟨u + ((k : E) - (π u : E)), ?_⟩
    change Φ 0 (u + ((k : E) - (π u : E))) = (T₀ u, k)
    rw [hΦ, map_zero, ContinuousLinearMap.zero_apply, add_zero]
    have h1 : T₀ ((k : E) - (π u : E)) = 0 := hk'
    have h2 : π ((k : E) - (π u : E)) = k - π u := by
      have := hπ ⟨_, hk'⟩
      rw [this]; rfl
    simp [map_add, h1, h2]
  let ε₀ : E ≃L[ℝ] E' × K := ContinuousLinearEquiv.ofBijective (Φ 0) hinj hsurj
  have hε₀ : (ε₀ : E →L[ℝ] E' × K) = Φ 0 := ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hopen : ∀ᶠ x in 𝓝 (0 : X), Φ x ∈ range ((↑) : (E ≃L[ℝ] E' × K) → E →L[ℝ] E' × K) :=
    hΦs.continuous.continuousAt.eventually_mem
      (ContinuousLinearEquiv.isOpen.mem_nhds ⟨ε₀, hε₀⟩)
  let v : X → Fin m → E := fun x i => (Φ x).inverse (0, kb i)
  have hv : ∀ i, ContDiffAt ℝ 1 (fun x => v x i) 0 := by
    intro i
    have h1 : ContDiffAt ℝ 1 ContinuousLinearMap.inverse (Φ 0) := hε₀ ▸ contDiffAt_map_inverse ε₀
    exact (h1.comp (0 : X) hΦs.contDiffAt).clm_apply contDiffAt_const
  have hv0 : ∀ i, v 0 i = kb i := by
    intro i
    have h1 : (Φ 0).inverse = (ε₀.symm : E' × K →L[ℝ] E) := by
      rw [← hε₀, ContinuousLinearMap.inverse_equiv]
    simp only [v, h1]
    show ε₀.symm (0, kb i) = kb i
    rw [ContinuousLinearEquiv.symm_apply_eq]
    have h2 : ε₀ (kb i : E) = Φ 0 (kb i) := by rw [← hε₀]; rfl
    rw [h2, hΦ, map_zero, ContinuousLinearMap.zero_apply, add_zero]
    have h3 : T₀ (kb i : E) = 0 := (kb i).2
    rw [h3, hπ]
  let V : X → ℕ → E := fun x k => if h : k < m then v x ⟨k, h⟩ else 0
  have hVk : ∀ x, ∀ k (hk : k < m), V x k = v x ⟨k, hk⟩ := fun x k hk => dif_pos hk
  have hVs : ∀ k < m, ContDiffAt ℝ 1 (fun x => V x k) 0 := by
    intro k hk
    have : (fun x => V x k) = fun x => v x ⟨k, hk⟩ := funext fun x => hVk x k hk
    rw [this]; exact hv _
  have horth : ∀ i < m, ∀ j < m, b (V 0 i) (V 0 j) = if i = j then 1 else 0 := by
    intro i hi j hj
    rw [hVk 0 i hi, hVk 0 j hj, hv0, hv0, hkb]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg (fun h' => h (congrArg Fin.val h')), if_neg h]
  have hgs := contDiffAt_orthonormalize_of_orthonormal b V m 0 hVs horth
  have hposev : ∀ᶠ x in 𝓝 (0 : X), ∀ k : Fin m, 0 < b (orthonormalizeUnnormalized b (V x) k) (orthonormalizeUnnormalized b (V x) k) := by
    refine eventually_all.2 fun k => ?_
    have hu := (hgs k k.2).2.2.2
    have hq : ContinuousAt (fun x => b (orthonormalizeUnnormalized b (V x) k) (orthonormalizeUnnormalized b (V x) k)) 0 :=
      ((b.contDiff.contDiffAt.comp (0 : X) hu).clm_apply hu).continuousAt
    refine continuousAt_const.eventually_lt hq ?_
    rw [(hgs k k.2).2.2.1, horth k k.2 k k.2, if_pos rfl]; norm_num
  let e : X → Fin m → E := fun x i => orthonormalize b (V x) i
  have he : ContDiffAt ℝ 1 e 0 := contDiffAt_pi.2 fun i => (hgs i i.2).1
  obtain ⟨C, t, ht, hL⟩ := he.exists_lipschitzOnWith
  refine ⟨m, t ∩ {x | Φ x ∈ range ((↑) : (E ≃L[ℝ] E' × K) → E →L[ℝ] E' × K) ∧
    ∀ k : Fin m, 0 < b (orthonormalizeUnnormalized b (V x) k) (orthonormalizeUnnormalized b (V x) k)}, e, C,
    inter_mem ht (hopen.and hposev), hL.mono inter_subset_left, ?_⟩
  rintro x ⟨-, ⟨ε, hε⟩, hx⟩
  have hpx : ∀ k < m, 0 < b (orthonormalizeUnnormalized b (V x) k) (orthonormalizeUnnormalized b (V x) k) := fun k hk => hx ⟨k, hk⟩
  have hinv : (Φ x).inverse = (ε.symm : E' × K →L[ℝ] E) := by
    rw [← hε, ContinuousLinearMap.inverse_equiv]
  have hεΦ : ∀ u, ε u = Φ x u := fun u => by rw [← hε]; rfl
  have hg : ∀ k : K, (T₀ + B x) (ε.symm (0, k)) = 0 ∧ π (ε.symm (0, k)) = k := by
    intro k
    have h1 := ε.apply_symm_apply (0, k)
    rw [hεΦ, hΦ, Prod.mk.injEq] at h1
    exact ⟨by simpa using h1.1, h1.2⟩
  have hvx : ∀ i, v x i = ε.symm (0, kb i) := fun i => by simp only [v, hinv]; rfl
  set S := (T₀ + B x : E →L[ℝ] E').ker
  have hVS : ∀ k, V x k ∈ S := by
    intro k
    by_cases hk : k < m
    · rw [hVk x k hk, hvx]; exact (hg _).1
    · simp only [V, dif_neg hk]; exact S.zero_mem
  refine ⟨fun i => orthonormalize_mem b (V x) S hVS i, fun i j => ?_, fun u hu => ?_⟩
  · have := apply_orthonormalize_eq_ite b hb (V x) m hpx i i.2 j j.2
    simp only [e, this, Fin.val_inj]
  · have hu' : Φ x u = (0, π u) := by rw [hΦ]; simpa using hu
    have hu2 : u = ε.symm (0, π u) := by
      rw [ContinuousLinearEquiv.eq_symm_apply, hεΦ, hu']
    let gL : K →ₗ[ℝ] E := (ε.symm : E' × K →L[ℝ] E).toLinearMap.comp (LinearMap.inr ℝ E' K)
    have hmem : π u ∈ Submodule.span ℝ (range kb) := by rw [hspan]; trivial
    have h3 := Submodule.apply_mem_span_image_of_mem_span gL hmem
    rw [← range_comp] at h3
    have hle : Submodule.span ℝ (range (gL ∘ kb)) ≤ Submodule.span ℝ (range (e x)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have := mem_span_orthonormalize b (V x) m hpx i i.2
      rw [hVk x i i.2, hvx] at this
      exact this
    rw [hu2]
    exact hle h3

end BilinearOrthonormalization
open BilinearOrthonormalization

theorem existsBoundedDilationOrthonormalKernelFrame_holds : ExistsBoundedDilationOrthonormalKernelFrame := by
  intro X _ _ _ E _ _ _ E' _ _ _ T₀ B b hT hK hb hpos
  exact exists_boundedDilation_orthonormal_kernel_frame T₀ B b hT hK hb hpos

instance instFactKernelFrameExists : Fact ExistsBoundedDilationOrthonormalKernelFrame := ⟨existsBoundedDilationOrthonormalKernelFrame_holds⟩

end MonopoleEquations
