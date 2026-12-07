import MonopoleEquations.ThickenedFiniteIndexSystems.TrivialBundleSection
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace TrivialBundleCharts
open ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  (𝒢 : ParametrizedGaugeSystem X Y L L' G)

theorem configurationAction_apply_inv_apply (g : G) (x : X) : 𝒢.configurationAction g (𝒢.configurationAction g⁻¹ x) = x := by
  have h := map_mul 𝒢.configurationAction g g⁻¹
  rw [mul_inv_cancel, map_one] at h
  exact (congrArg (fun e : X ≃L[ℝ] X => e x) h).symm

theorem fderiv_eq_fderiv_action_comp_of_invariant (hV : 𝒢.IsAdmissible) {r : ℕ} (s : ℝ × X → StandardInnerSpace r) (hs : ContDiffOn ℝ ∞ s 𝒢.domain)
    (hinv : ∀ t x g, (t, x) ∈ 𝒢.domain → s (t, 𝒢.action t g x) = s (t, x)) (t : ℝ) (x : X) (g : G)
    (hx : (t, x) ∈ 𝒢.domain) :
    fderiv ℝ (fun y => s (t, y)) x =
      fderiv ℝ (fun y => s (t, y)) (𝒢.action t g x) ∘L (𝒢.configurationAction g : X →L[ℝ] X) := by
  have hact : HasFDerivAt (fun y => 𝒢.action t g y) (𝒢.configurationAction g : X →L[ℝ] X) x := by
    have : (fun y => 𝒢.action t g y) = fun y => (𝒢.configurationAction g : X →L[ℝ] X) y + (𝒢.action t g x - 𝒢.configurationAction g x) := by
      funext y
      rw [show 𝒢.action t g y = (𝒢.action t g y - 𝒢.action t g x) + 𝒢.action t g x by abel, hV.act_sub_act, map_sub]
      simp only [ContinuousLinearEquiv.coe_coe]; abel
    rw [this]
    exact (𝒢.configurationAction g : X →L[ℝ] X).hasFDerivAt.add_const _
  have hopen : {y : X | (t, y) ∈ 𝒢.domain} ∈ 𝓝 x :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hV.isOpen_domain.mem_nhds hx)
  have eqf : (fun y => s (t, y)) =ᶠ[𝓝 x] (fun y => s (t, y)) ∘ (fun y => 𝒢.action t g y) :=
    Filter.eventually_of_mem hopen fun y hy => (hinv t y g hy).symm
  have hmem : (t, 𝒢.action t g x) ∈ 𝒢.domain := hV.act_mem_domain t x g hx
  have hds : DifferentiableAt ℝ (fun y => s (t, y)) (𝒢.action t g x) :=
    ((hs.differentiableOn (by simp)).differentiableAt (hV.isOpen_domain.mem_nhds hmem)).comp _
      (hasFDerivAt_prodMk_right t _).differentiableAt
  rw [eqf.fderiv_eq, fderiv_comp x hds hact.differentiableAt, hact.fderiv]

theorem exists_kernelBasis_sliceDetFDeriv_eq_det [Fact OrbitMapOpenSeparated] [Fact BasisSignWellDefined] [Fact LiftedChartTransitionsSmooth] (hV : 𝒢.IsAdmissible) {r : ℕ}
    {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace r} (hR : 𝒢.InvariantOrientation r R)
    (hsurj : ∀ z ∈ 𝒢.zeroSet, Function.Surjective (𝒢.linearizedEquation z.1 z.2)) (s : ℝ × X → StandardInnerSpace r)
    (hs : ContDiffOn ℝ ∞ s 𝒢.domain) (hinv : ∀ t x g, (t, x) ∈ 𝒢.domain → s (t, 𝒢.action t g x) = s (t, x))
    {I : Type} (V : I → Set (ℝ × RealCoordinateSpace r)) (ψ : I → ℝ × RealCoordinateSpace r → X) (hch : ∀ i, 𝒢.IsLiftedChart (V i) (ψ i))
    (hg : ∀ i, ∀ v ∈ V i, 𝒢.orientationSign R v.1 (ψ i v) (fibreFderiv (ψ i) v) = 1) (y₀ : I → 𝒢.orbitZeroSet)
    (hcov : ∀ y : 𝒢.orbitZeroSet, ∃ i, ∃ v ∈ V i, orbitZeroSetChartMap 𝒢 (ψ i) (y₀ i) v = y) (z : ℝ × X) (hz : z ∈ 𝒢.zeroSet) (i : I)
    (hy : (⟨𝒢.toOrbitSpace z, z, hz, rfl⟩ : 𝒢.orbitZeroSet) ∈ (chartPartialHomeomorph 𝒢 hV (hch i) (y₀ i)).source) :
    ∃ v : RealCoordinateSpace r →L[ℝ] X, 𝒢.IsKernelBasisModOrbit z.1 z.2 v ∧ 𝒢.orientationSign R z.1 z.2 v = 1 ∧
      (trivialBundleSection 𝒢 hV hR hsurj s hs hinv V ψ hch hg y₀ hcov).sliceDetFDeriv i ⟨𝒢.toOrbitSpace z, z, hz, rfl⟩ =
        (fderiv ℝ (fun x => s (z.1, x)) z.2 ∘L v).det := by
  obtain ⟨hv0, hfq⟩ := chartPartialHomeomorph_mem_and_left_inv 𝒢 hV (hch i) (y₀ i) hy
  set v₀ := chartPartialHomeomorph 𝒢 hV (hch i) (y₀ i) ⟨𝒢.toOrbitSpace z, z, hz, rfl⟩ with hv₀
  have hπ : 𝒢.toOrbitSpace (v₀.1, ψ i v₀) = 𝒢.toOrbitSpace z := by
    have := congrArg Subtype.val hfq
    rwa [coe_orbitZeroSetChartMap 𝒢 (hch i) (y₀ i) hv0] at this
  obtain ⟨ht, g, hgz⟩ := (((Fact.out : OrbitMapOpenSeparated) X Y L L' G 𝒢 hV).2.2.1 z (v₀.1, ψ i v₀)).1 hπ.symm
  simp only at ht hgz
  have hj : (trivialBundleSection 𝒢 hV hR hsurj s hs hinv V ψ hch hg y₀ hcov).sliceDetFDeriv i ⟨𝒢.toOrbitSpace z, z, hz, rfl⟩ =
      (fderiv ℝ (fun x => s (v₀.1, x)) (ψ i v₀) ∘L fibreFderiv (ψ i) v₀).det := by
    show (fderiv ℝ (fun u => descendedFunction 𝒢 s (orbitZeroSetChartMap 𝒢 (ψ i) (y₀ i) (timeOnQuotient 𝒢 hV ⟨𝒢.toOrbitSpace z, z, hz, rfl⟩, u))) v₀.2).det = _
    rw [timeOnQuotient_toOrbitSpace 𝒢 hV z hz, ← ht]
    have hv0' : (v₀.1, v₀.2) ∈ V i := hv0
    have hnb : {u : RealCoordinateSpace r | (v₀.1, u) ∈ V i} ∈ 𝓝 v₀.2 :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds ((hch i).isOpen.mem_nhds hv0')
    have hev : (fun u => descendedFunction 𝒢 s (orbitZeroSetChartMap 𝒢 (ψ i) (y₀ i) (v₀.1, u))) =ᶠ[𝓝 v₀.2]
        (fun x => s (v₀.1, x)) ∘ (fun u => ψ i (v₀.1, u)) :=
      Filter.eventually_of_mem hnb fun u hu => descendedFunction_orbitZeroSetChartMap 𝒢 hV (hch i) (y₀ i) s hinv hu
    have hmem : (v₀.1, ψ i v₀) ∈ 𝒢.domain := ((hch i).mem_zeroSet v₀ hv0).1
    have hds : DifferentiableAt ℝ (fun x => s (v₀.1, x)) (ψ i (v₀.1, v₀.2)) :=
      ((hs.differentiableOn (by simp)).differentiableAt (hV.isOpen_domain.mem_nhds hmem)).comp _
        (hasFDerivAt_prodMk_right v₀.1 _).differentiableAt
    have hdψ : DifferentiableAt ℝ (fun u => ψ i (v₀.1, u)) v₀.2 :=
      (((hch i).contDiffOn.differentiableOn (by simp)).differentiableAt ((hch i).isOpen.mem_nhds hv0)).comp v₀.2
        (hasFDerivAt_prodMk_right v₀.1 v₀.2).differentiableAt
    rw [hev.fderiv_eq, fderiv_comp v₀.2 hds hdψ]
    rfl
  have hzZ : (z.1, 𝒢.action z.1 g z.2) ∈ 𝒢.zeroSet := by
    have := (hch i).mem_zeroSet v₀ hv0; rwa [ht, hgz] at this
  have hb : 𝒢.IsKernelBasisModOrbit z.1 (𝒢.action z.1 g z.2) (fibreFderiv (ψ i) v₀) := by
    have := (hch i).isBasis_fibreDeriv v₀ hv0; rwa [ht, hgz] at this
  have hsg1 : 𝒢.orientationSign R z.1 (𝒢.action z.1 g z.2) (fibreFderiv (ψ i) v₀) = 1 := by
    have := hg i v₀ hv0; rwa [ht, hgz] at this
  have hS := (Fact.out : BasisSignWellDefined) X Y L L' G 𝒢 hV r R hR z.1 _ hzZ (hsurj _ hzZ)
  have hgauge := (hS.2 _ hb).2.2.2.1 g⁻¹
  have hback : 𝒢.action z.1 g⁻¹ (𝒢.action z.1 g z.2) = z.2 := by
    rw [← hV.act_mul, inv_mul_cancel, hV.act_one]
  rw [hback] at hgauge
  refine ⟨(𝒢.configurationAction g⁻¹ : X →L[ℝ] X) ∘L fibreFderiv (ψ i) v₀, hgauge.1, hgauge.2.trans hsg1, ?_⟩
  rw [hj, ht, hgz, fderiv_eq_fderiv_action_comp_of_invariant 𝒢 hV s hs hinv z.1 z.2 g hz.1]
  congr 1
  ext u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, configurationAction_apply_inv_apply]

end TrivialBundleCharts
end MonopoleEquations
