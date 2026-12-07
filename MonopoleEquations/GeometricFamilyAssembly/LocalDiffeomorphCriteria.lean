import MonopoleEquations.GeometricFamilyAssembly.BubbleGluingConditions
open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.GluedChartAtlas

section
variable {E₁ E₂ E₃ H₁ H₂ H₃ : Type}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  {I₃ : ModelWithCorners ℝ E₃ H₃}
  {P₁ P₂ P₃ : Type} [TopologicalSpace P₁] [ChartedSpace H₁ P₁]
  [TopologicalSpace P₂] [ChartedSpace H₂ P₂] [TopologicalSpace P₃] [ChartedSpace H₃ P₃]

theorem isLocalDiffeomorphAt_of_invOn {f : P₁ → P₂} {g : P₂ → P₁} {S : Set P₁} {T : Set P₂} (hS : IsOpen S)
    (hT : IsOpen T) (hf : MapsTo f S T) (hg : MapsTo g T S) (hgf : ∀ x ∈ S, g (f x) = x)
    (hfg : ∀ y ∈ T, f (g y) = y) (sf : ContMDiffOn I₁ I₂ ∞ f S) (sg : ContMDiffOn I₂ I₁ ∞ g T)
    {x : P₁} (hx : x ∈ S) : IsLocalDiffeomorphAt I₁ I₂ ∞ f x :=
  ⟨{ toFun := f, invFun := g, source := S, target := T, map_source' := hf, map_target' := hg,
     left_inv' := hgf, right_inv' := hfg, open_source := hS, open_target := hT,
     contMDiffOn_toFun := sf, contMDiffOn_invFun := sg }, hx, fun _ _ => rfl⟩

theorem isLocalDiffeomorphAt_congr_of_eventuallyEq {f g : P₁ → P₂} {x : P₁} (hf : IsLocalDiffeomorphAt I₁ I₂ ∞ f x)
    (h : g =ᶠ[𝓝 x] f) : IsLocalDiffeomorphAt I₁ I₂ ∞ g x := by
  obtain ⟨W, hW, hWo, hxW⟩ := _root_.mem_nhds_iff.1 h
  obtain ⟨Φ, hx, he⟩ := hf
  let Ψ : PartialDiffeomorph I₁ I₁ P₁ P₁ ∞ :=
    { toFun := id, invFun := id, source := W, target := W, map_source' := fun _ h => h,
      map_target' := fun _ h => h, left_inv' := fun _ _ => rfl, right_inv' := fun _ _ => rfl,
      open_source := hWo, open_target := hWo,
      contMDiffOn_toFun := contMDiffOn_id, contMDiffOn_invFun := contMDiffOn_id }
  refine ⟨Ψ.trans Φ, ⟨hxW, hx⟩, fun y hy => ?_⟩
  exact (hW hy.1).trans (he hy.2)

theorem isLocalDiffeomorphAt_comp {f : P₁ → P₂} {g : P₂ → P₃} {x : P₁} {y : P₂}
    (hg : IsLocalDiffeomorphAt I₂ I₃ ∞ g y) (hf : IsLocalDiffeomorphAt I₁ I₂ ∞ f x)
    (h : f x = y) : IsLocalDiffeomorphAt I₁ I₃ ∞ (g ∘ f) x := by
  subst h; exact hf.comp _ _ hg
end

section
variable {E F E₂ F₂ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂]

theorem isLocalDiffeomorphAt_continuousLinearEquiv (L : E ≃L[ℝ] F) (x : E) : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ L x :=
  isLocalDiffeomorphAt_of_invOn (g := L.symm) (S := univ) (T := univ) isOpen_univ isOpen_univ (mapsTo_univ _ _)
    (mapsTo_univ _ _) (fun x _ => L.symm_apply_apply x) (fun y _ => L.apply_symm_apply y)
    L.contDiff.contMDiff.contMDiffOn L.symm.contDiff.contMDiff.contMDiffOn (mem_univ x)

theorem isLocalDiffeomorphAt_id (x : E) : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (id : E → E) x :=
  isLocalDiffeomorphAt_continuousLinearEquiv (ContinuousLinearEquiv.refl ℝ E) x

theorem isLocalDiffeomorphAt_prodMap {f : E → F} {g : E₂ → F₂} {x₁ : E} {x₂ : E₂}
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x₁)
    (hg : IsLocalDiffeomorphAt 𝓘(ℝ, E₂) 𝓘(ℝ, F₂) ∞ g x₂) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E × E₂) 𝓘(ℝ, F × F₂) ∞ (Prod.map f g) (x₁, x₂) := by
  obtain ⟨Φ, h1, e1⟩ := hf
  obtain ⟨Ψ, h2, e2⟩ := hg
  have a1 := contMDiffOn_iff_contDiffOn.1 Φ.contMDiffOn_toFun
  have a2 := contMDiffOn_iff_contDiffOn.1 Ψ.contMDiffOn_toFun
  have b1 := contMDiffOn_iff_contDiffOn.1 Φ.contMDiffOn_invFun
  have b2 := contMDiffOn_iff_contDiffOn.1 Ψ.contMDiffOn_invFun
  refine isLocalDiffeomorphAt_of_invOn (S := Φ.source ×ˢ Ψ.source) (T := Φ.target ×ˢ Ψ.target)
    (g := Prod.map Φ.invFun Ψ.invFun) (Φ.open_source.prod Ψ.open_source)
    (Φ.open_target.prod Ψ.open_target) ?_ ?_ ?_ ?_ ?_ ?_ ⟨h1, h2⟩
  · intro p hp
    refine ⟨?_, ?_⟩
    · show f p.1 ∈ _; rw [e1 hp.1]; exact Φ.map_source' hp.1
    · show g p.2 ∈ _; rw [e2 hp.2]; exact Ψ.map_source' hp.2
  · intro p hp; exact ⟨Φ.map_target' hp.1, Ψ.map_target' hp.2⟩
  · intro p hp
    show (Φ.invFun (f p.1), Ψ.invFun (g p.2)) = p
    rw [e1 hp.1, e2 hp.2]
    exact Prod.ext (Φ.left_inv' hp.1) (Ψ.left_inv' hp.2)
  · intro p hp
    show (f (Φ.invFun p.1), g (Ψ.invFun p.2)) = p
    rw [e1 (Φ.map_target' hp.1), e2 (Ψ.map_target' hp.2)]
    exact Prod.ext (Φ.right_inv' hp.1) (Ψ.right_inv' hp.2)
  · rw [contMDiffOn_iff_contDiffOn]
    refine (a1.prodMap a2).congr fun p hp => ?_
    show (f p.1, g p.2) = (Φ p.1, Ψ p.2)
    rw [e1 hp.1, e2 hp.2]
  · rw [contMDiffOn_iff_contDiffOn]
    exact b1.prodMap b2
end

theorem bijective_smul_one_of_ne_zero (a : ℂ) (ha : a ≠ 0) : Function.Bijective (a • (1 : ℂ →L[ℝ] ℂ)) := by
  constructor
  · intro x y h
    have h2 : a * x = a * y := by simpa using h
    exact mul_left_cancel₀ ha h2
  · intro y
    exact ⟨a⁻¹ * y, by simp [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha]⟩

theorem isLocalDiffeomorphAt_complexExp [Fact LocalDiffeomorphCriteria] (z : ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Complex.exp z := by
  refine (Fact.out : LocalDiffeomorphCriteria).1 ℂ ℂ Complex.exp z
    (Filter.Eventually.of_forall fun v => Complex.contDiff_exp.contDiffAt) ?_
  rw [(Complex.hasDerivAt_exp z).complexToReal_fderiv.fderiv]
  exact bijective_smul_one_of_ne_zero _ (Complex.exp_ne_zero z)

theorem isLocalDiffeomorphAt_of_deriv_pos [Fact LocalDiffeomorphCriteria] {H : ℝ → ℝ} {s : Set ℝ} {h : ℝ} (hs : IsOpen s) (hh : h ∈ s)
    (hH : ContDiffOn ℝ ∞ H s) (hd : 0 < deriv H h) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ H h := by
  have hc : ∀ᶠ v in 𝓝 h, ContDiffAt ℝ ∞ H v :=
    Filter.eventually_of_mem (hs.mem_nhds hh) fun v hv => hH.contDiffAt (hs.mem_nhds hv)
  refine (Fact.out : LocalDiffeomorphCriteria).1 ℝ ℝ H h hc ?_
  have hD : DifferentiableAt ℝ H h := (hc.self_of_nhds).differentiableAt (by simp)
  rw [hD.hasDerivAt.hasFDerivAt.fderiv]
  constructor
  · intro x y hxy
    have h2 : x * deriv H h = y * deriv H h := by simpa using hxy
    exact mul_right_cancel₀ hd.ne' h2
  · intro y
    refine ⟨y / deriv H h, ?_⟩
    have : y / deriv H h * deriv H h = y := div_mul_cancel₀ y hd.ne'
    simpa using this

end MonopoleEquations.GluedChartAtlas
