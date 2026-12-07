import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.HandleDecompositionChains.BasedChainComplex

open CategoryTheory CategoryTheory.Limits Matrix ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad.HandleChainComplex

noncomputable section

namespace FourManifoldQuotient.HandleComplexDuality

variable {m : ℕ} (H : BasedChainComplex m)

lemma coboundary_dotProduct (l : ℕ) (v : H.Chains ℤ l) (x : H.Chains ℤ (l + 1)) :
    H.coboundary ℤ l v ⬝ᵥ x = v ⬝ᵥ H.boundary ℤ l x := by
  rw [BasedChainComplex.coboundary_apply, BasedChainComplex.boundary_apply, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

lemma eq_of_dotProduct_eq {ι : Type} [Fintype ι] [DecidableEq ι] (u v : ι → ℤ) (h : ∀ x, u ⬝ᵥ x = v ⬝ᵥ x) : u = v := by
  ext i
  have := h (Pi.single i 1)
  rwa [dotProduct_single, dotProduct_single, mul_one, mul_one] at this

lemma dotProduct_apply_single_eq {ι : Type} [Fintype ι] [DecidableEq ι] (G : (ι → ℤ) →ₗ[ℤ] ℤ) (x : ι → ℤ) :
    (fun i => G (Pi.single i 1)) ⬝ᵥ x = G x := by
  rw [LinearMap.pi_apply_eq_sum_univ G x, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  congr 2
  ext j
  simp [Pi.single_apply, eq_comm]

theorem exists_generalizedInverse_boundary_zero (hP : Module.Projective ℤ (H.homology ℤ 0)) :
    ∃ σ : H.Chains ℤ 0 →ₗ[ℤ] H.Chains ℤ 1, ∀ x, H.boundary ℤ 0 (σ (H.boundary ℤ 0 x)) = H.boundary ℤ 0 x := by
  classical
  let P := LinearMap.ker (H.boundaryToPred ℤ 0)
  let Z : Submodule ℤ P := LinearMap.range (H.boundaryToCycles ℤ 0)
  have : Module.Projective ℤ (P ⧸ Z) := Module.Projective.of_equiv (H.homologyEquivQuotient ℤ 0)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property Z.mkQ LinearMap.id (Submodule.mkQ_surjective Z)
  have hmem : ∀ p : P, ((LinearMap.id : P →ₗ[ℤ] P) - s ∘ₗ Z.mkQ) p ∈ Z := by
    intro p
    have h2 : Z.mkQ (s (Z.mkQ p)) = Z.mkQ p := LinearMap.congr_fun hs (Z.mkQ p)
    have h3 : Z.mkQ (((LinearMap.id : P →ₗ[ℤ] P) - s ∘ₗ Z.mkQ) p) = 0 := by
      rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub, h2, sub_self]
    rwa [← LinearMap.mem_ker, Submodule.ker_mkQ] at h3
  let ρ : P →ₗ[ℤ] Z := LinearMap.codRestrict Z ((LinearMap.id : P →ₗ[ℤ] P) - s ∘ₗ Z.mkQ) hmem
  have hρ : ∀ z : Z, ρ z = z := by
    intro z
    apply Subtype.ext
    have h0 : Z.mkQ (z : P) = 0 := (Submodule.Quotient.mk_eq_zero Z).2 z.2
    change (z : P) - s (Z.mkQ (z : P)) = z
    rw [h0, map_zero, sub_zero]
  have hall : ∀ x : H.Chains ℤ 0, x ∈ P := fun x => by simp [P]
  let ι0 : H.Chains ℤ 0 →ₗ[ℤ] P := LinearMap.codRestrict P LinearMap.id hall
  have : Module.Projective ℤ P :=
    Module.Projective.of_split P.subtype ι0 (LinearMap.ext fun z => Subtype.ext rfl)
  have : Module.Projective ℤ Z := Module.Projective.of_split Z.subtype ρ (LinearMap.ext fun z => hρ z)
  let f : H.Chains ℤ 1 →ₗ[ℤ] Z := (H.boundaryToCycles ℤ 0).rangeRestrict
  obtain ⟨τ, hτ⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (LinearMap.surjective_rangeRestrict _))
  refine ⟨τ ∘ₗ ρ ∘ₗ ι0, fun x => ?_⟩
  have h1 : ι0 (H.boundary ℤ 0 x) = H.boundaryToCycles ℤ 0 x := Subtype.ext rfl
  have h2 : ρ (H.boundaryToCycles ℤ 0 x) = ⟨H.boundaryToCycles ℤ 0 x, LinearMap.mem_range_self _ x⟩ := hρ ⟨_, _⟩
  have h3 := LinearMap.congr_fun hτ ⟨H.boundaryToCycles ℤ 0 x, LinearMap.mem_range_self _ x⟩
  have h4 := congrArg (fun w : Z => ((w : P) : H.Chains ℤ 0)) h3
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h4
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, h2]
  exact h4

theorem ker_coboundary_one_eq_range (hex : LinearMap.range (H.boundary ℤ 1) = LinearMap.ker (H.boundary ℤ 0))
    (σ : H.Chains ℤ 0 →ₗ[ℤ] H.Chains ℤ 1) (hσ : ∀ x, H.boundary ℤ 0 (σ (H.boundary ℤ 0 x)) = H.boundary ℤ 0 x) :
    LinearMap.ker (H.coboundary ℤ 1) = LinearMap.range (H.coboundary ℤ 0) := by
  apply le_antisymm
  · intro φ hφ
    rw [LinearMap.mem_ker] at hφ
    have horth : ∀ x, φ ⬝ᵥ H.boundary ℤ 1 x = 0 := fun x => by rw [← coboundary_dotProduct, hφ, zero_dotProduct]
    have hker : ∀ z, H.boundary ℤ 0 z = 0 → φ ⬝ᵥ z = 0 := fun z hz => by
      have hz' : z ∈ LinearMap.range (H.boundary ℤ 1) := by rw [hex]; exact hz
      obtain ⟨x, rfl⟩ := hz'
      exact horth x
    refine ⟨(LinearMap.toMatrix' σ)ᵀ *ᵥ φ, ?_⟩
    apply eq_of_dotProduct_eq
    intro x
    rw [coboundary_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, LinearMap.toMatrix'_mulVec]
    have h := hker (x - σ (H.boundary ℤ 0 x)) (by rw [map_sub, hσ, sub_self])
    rw [dotProduct_sub, sub_eq_zero] at h
    exact h.symm
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, BasedChainComplex.coboundary_comp_coboundary, LinearMap.zero_apply]

theorem mem_range_coboundary_one_of_smul_mem (hex : LinearMap.range (H.boundary ℤ 1) = LinearMap.ker (H.boundary ℤ 0))
    (σ : H.Chains ℤ 0 →ₗ[ℤ] H.Chains ℤ 1) (hσ : ∀ x, H.boundary ℤ 0 (σ (H.boundary ℤ 0 x)) = H.boundary ℤ 0 x)
    (n : ℤ) (hn : n ≠ 0) (φ : H.Chains ℤ 2) (hφ : n • φ ∈ LinearMap.range (H.coboundary ℤ 1)) :
    φ ∈ LinearMap.range (H.coboundary ℤ 1) := by
  obtain ⟨ψ, hψ⟩ := hφ
  have hdiv : ∀ x : H.Chains ℤ 2, ψ ⬝ᵥ H.boundary ℤ 1 x = n * (φ ⬝ᵥ x) := fun x => by
    rw [← coboundary_dotProduct, hψ, smul_dotProduct, smul_eq_mul]
  let p : H.Chains ℤ 1 →ₗ[ℤ] H.Chains ℤ 1 := LinearMap.id - σ ∘ₗ H.boundary ℤ 0
  have hp : ∀ c, p c = c - σ (H.boundary ℤ 0 c) := fun c => rfl
  have hdvd : ∀ c, n ∣ ψ ⬝ᵥ p c := fun c => by
    have hk : p c ∈ LinearMap.range (H.boundary ℤ 1) := by
      rw [hex, LinearMap.mem_ker, hp, map_sub, hσ, sub_self]
    obtain ⟨x, hx⟩ := hk
    rw [← hx, hdiv]
    exact dvd_mul_right _ _
  let G : H.Chains ℤ 1 →ₗ[ℤ] ℤ :=
    { toFun := fun c => (ψ ⬝ᵥ p c) / n
      map_add' := fun a b => by
        rw [map_add, dotProduct_add]
        exact Int.add_ediv_of_dvd_left (hdvd a)
      map_smul' := fun r a => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [map_smul, dotProduct_smul, smul_eq_mul, Int.mul_ediv_assoc r (hdvd a)] }
  refine ⟨fun i => G (Pi.single i 1), ?_⟩
  apply eq_of_dotProduct_eq
  intro x
  rw [coboundary_dotProduct, dotProduct_apply_single_eq]
  show (ψ ⬝ᵥ p (H.boundary ℤ 1 x)) / n = φ ⬝ᵥ x
  have hpx : p (H.boundary ℤ 1 x) = H.boundary ℤ 1 x := by
    rw [hp, H.boundary_boundary_apply ℤ 0 x, map_zero, sub_zero]
  rw [hpx, hdiv, Int.mul_ediv_cancel_left _ hn]

variable {H} {H' : BasedChainComplex m}

theorem isZero_homology_of_duality (ρ : BasedChainComplex.Duality H H') (k l : ℕ) (h : k + l = m)
    (hex : LinearMap.ker (H.coboundary ℤ l) = LinearMap.range (H.coboundaryFromPred ℤ l)) : IsZero (H'.homology ℤ k) := by
  rw [H'.isZero_homology_iff ℤ k]
  apply Submodule.map_injective_of_injective (ρ.chainEquiv ℤ k l h).injective
  rw [ρ.map_range_boundary ℤ k l h, ρ.map_ker_boundaryToPred ℤ k l h]
  exact hex.symm

theorem torsionFree_homology_of_duality (ρ : BasedChainComplex.Duality H H') (k : ℕ) (h : k + 2 = m)
    (hdiv : ∀ n : ℤ, n ≠ 0 → ∀ φ : H.Chains ℤ 2, n • φ ∈ LinearMap.range (H.coboundary ℤ 1) → φ ∈ LinearMap.range (H.coboundary ℤ 1))
    (n : ℤ) (hn : n ≠ 0) (x : H'.homology ℤ k) (hx : n • x = 0) : x = 0 := by
  let e := H'.homologyEquivQuotient ℤ k
  suffices hex : e x = 0 from (LinearEquiv.map_eq_zero_iff e).1 hex
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (e x)
  have hnx : e (n • x) = 0 := by rw [hx, map_zero]
  rw [map_zsmul, ← hc, ← Submodule.mkQ_apply, ← map_zsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hnx
  obtain ⟨y, hy⟩ := hnx
  have hy' : H'.boundary ℤ k y = n • (c : H'.Chains ℤ k) := by
    have := congrArg Subtype.val hy
    simpa using this
  have hR : LinearMap.range (H.coboundaryFromPred ℤ 2) = LinearMap.range (H.coboundary ℤ 1) := rfl
  have hmap := ρ.map_range_boundary ℤ k 2 h
  rw [hR] at hmap
  have h1 : ρ.chainEquiv ℤ k 2 h (n • (c : H'.Chains ℤ k)) ∈ LinearMap.range (H.coboundary ℤ 1) := by
    rw [← hmap]
    exact Submodule.mem_map_of_mem ⟨y, hy'⟩
  rw [map_zsmul] at h1
  have h2 := hdiv n hn _ h1
  rw [← hmap] at h2
  obtain ⟨z, hz, hzc⟩ := Submodule.mem_map.1 h2
  have hzc' : z = (c : H'.Chains ℤ k) := (ρ.chainEquiv ℤ k 2 h).injective hzc
  obtain ⟨w, hw⟩ := hz
  rw [← hc, Submodule.Quotient.mk_eq_zero]
  exact ⟨w, Subtype.ext (hw.trans hzc')⟩

omit H in
theorem torsionFree_homology_of_gt_dim (H' : BasedChainComplex m) (k : ℕ) (hk : m < k + 1)
    (n : ℤ) (hn : n ≠ 0) (x : H'.homology ℤ k) (hx : n • x = 0) : x = 0 := by
  let e := H'.homologyEquivQuotient ℤ k
  suffices hex : e x = 0 from (LinearEquiv.map_eq_zero_iff e).1 hex
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (e x)
  have hnx : e (n • x) = 0 := by rw [hx, map_zero]
  rw [map_zsmul, ← hc, ← Submodule.mkQ_apply, ← map_zsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hnx
  obtain ⟨y, hy⟩ := hnx
  have hy0 : y = 0 := H'.eq_zero_of_lt ℤ hk y
  rw [hy0, map_zero] at hy
  have hc0 : (c : H'.Chains ℤ k) = 0 := by
    have h1 : n • (c : H'.Chains ℤ k) = 0 := by
      have := congrArg Subtype.val hy
      simpa using this.symm
    funext i
    have h2 := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
    exact (mul_eq_zero.1 h2).resolve_left hn
  rw [← hc, Submodule.Quotient.mk_eq_zero]
  have : c = 0 := Subtype.ext hc0
  rw [this]
  exact zero_mem _

end FourManifoldQuotient.HandleComplexDuality
