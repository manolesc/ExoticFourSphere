import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningCompletionProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeFixingInverseFunction

theorem exists_openPartialHomeomorph_contDiffOn_symm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (hf : ContDiff ℝ ∞ f) (a : E)
    (ha : (fderiv ℝ f a).IsInvertible) :
    ∃ Φ : OpenPartialHomeomorph E F, (Φ : E → F) = f ∧ a ∈ Φ.source ∧
      ContDiffOn ℝ ∞ Φ.symm Φ.target := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hU : IsOpen {x | (fderiv ℝ f x).IsInvertible} :=
    (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := E) (F := F)).preimage
      (hf.continuous_fderiv (by simp))
  obtain ⟨e, he⟩ := ha
  have h1 : HasFDerivAt f (e : E →L[ℝ] F) a := he ▸ (hd a).hasFDerivAt
  let Φ₀ := hf.contDiffAt.toOpenPartialHomeomorph f h1 (by simp)
  refine ⟨Φ₀.restrOpen _ hU, rfl, ⟨hf.contDiffAt.mem_toOpenPartialHomeomorph_source h1 _, ⟨e, he⟩⟩, ?_⟩
  intro y hy
  have hs := (Φ₀.restrOpen _ hU).map_target hy
  obtain ⟨e', he'⟩ := hs.2
  refine ((Φ₀.restrOpen _ hU).contDiffAt_symm (f₀' := e') hy ?_ hf.contDiffAt).contDiffWithinAt
  rw [he']
  exact (hd _).hasFDerivAt

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G] {𝒢 : ParametrizedGaugeSystem X Y L L' G}

def gaugeFixingMap (𝒢 : ParametrizedGaugeSystem X Y L L' G) (x₀ : X) (z : L × ℝ × X) : L' × ℝ × X :=
  (𝒢.gaugeFixing z.2.1 x₀ (𝒢.action z.2.1 (𝒢.expMap z.1) z.2.2 - x₀), z.2)

theorem contDiff_gaugeFixingMap (h : 𝒢.SatisfiesGlobalAxioms) (x₀ : X) : ContDiff ℝ ∞ (gaugeFixingMap 𝒢 x₀) := by
  have h1 : ContDiff ℝ ∞ fun z : L × ℝ × X => 𝒢.gaugeFixing z.2.1 x₀ :=
    h.contDiff_gaugeFixing.comp ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const)
  exact (h1.clm_apply (h.contDiff_action_expMap.sub contDiff_const)).prodMk contDiff_snd

theorem isInvertible_fderiv_gaugeFixingMap_of_isInvertible (h : 𝒢.SatisfiesGlobalAxioms) (t : ℝ) (x : X) (hl : (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x).IsInvertible) :
    (fderiv ℝ (gaugeFixingMap 𝒢 x) (0, t, x)).IsInvertible := by
  have hd : HasFDerivAt (gaugeFixingMap 𝒢 x) (fderiv ℝ (gaugeFixingMap 𝒢 x) (0, t, x)) (0, t, x) :=
    ((contDiff_gaugeFixingMap h x).differentiable (by simp) _).hasFDerivAt
  set M := fderiv ℝ (gaugeFixingMap 𝒢 x) (0, t, x) with hM
  have h2 : ∀ v, (M v).2 = v.2 := by
    intro v
    have h3 := (ContinuousLinearMap.snd ℝ L' (ℝ × X)).hasFDerivAt.comp (0, t, x) hd
    have h4 : ((ContinuousLinearMap.snd ℝ L' (ℝ × X) : L' × ℝ × X → ℝ × X) ∘ gaugeFixingMap 𝒢 x) = Prod.snd := by
      funext z; rfl
    rw [h4] at h3
    exact congrArg (fun T : (L × ℝ × X) →L[ℝ] ℝ × X => T v) (h3.unique hasFDerivAt_snd)
  have h1 : ∀ a : L, (M (a, 0)).1 = (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x) a := by
    intro a
    have hA : HasFDerivAt (fun ξ : L => 𝒢.action t (𝒢.expMap ξ) x) (𝒢.infinitesimalAction t x) 0 := by
      have : ContDiff ℝ ∞ fun ξ : L => 𝒢.action t (𝒢.expMap ξ) x :=
        h.contDiff_action_expMap.comp (contDiff_id.prodMk (contDiff_const (c := (t, x))))
      exact (this.differentiable (by simp) 0).hasFDerivAt
    have hB : HasFDerivAt (fun ξ : L => (gaugeFixingMap 𝒢 x (ξ, t, x)).1) (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x) 0 :=
      (𝒢.gaugeFixing t x).hasFDerivAt.comp 0 (hA.sub_const x)
    have hC := (ContinuousLinearMap.fst ℝ L' (ℝ × X)).hasFDerivAt.comp (0 : L)
      (HasFDerivAt.comp (0 : L) hd (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : L) (t, x)))
    exact congrArg (fun T : L →L[ℝ] L' => T a) (hC.unique hB)
  have hsplit : ∀ (a : L) (w : ℝ × X), M (a, w) = M (a, 0) + M (0, w) := by
    intro a w
    rw [← map_add]; simp
  refine ⟨ContinuousLinearEquiv.ofBijective M ?_ ?_, rfl⟩
  · rw [LinearMap.ker_eq_bot']
    rintro ⟨a, w⟩ hv
    rw [ContinuousLinearMap.coe_coe] at hv
    have e1 : w = 0 := by simpa [hv] using (h2 (a, w)).symm
    subst e1
    have e2 : a = 0 := by
      apply hl.injective
      rw [← h1, hv, map_zero]; rfl
    subst e2
    rfl
  · rw [LinearMap.range_eq_top]
    rintro ⟨l, w⟩
    obtain ⟨a, ha⟩ := hl.surjective (l - (M (0, w)).1)
    refine ⟨(a, w), ?_⟩
    rw [ContinuousLinearMap.coe_coe]
    refine Prod.ext ?_ (h2 _)
    rw [hsplit, Prod.fst_add, h1, ha]
    abel

theorem exists_contDiffOn_gaugeFixing_action_eq_zero (h : 𝒢.SatisfiesGlobalAxioms) (z₀ : ℝ × X) (hl : (𝒢.gaugeFixing z₀.1 z₀.2 ∘L 𝒢.infinitesimalAction z₀.1 z₀.2).IsInvertible) :
    ∃ (N : Set (ℝ × X)) (ξ : ℝ × X → L), IsOpen N ∧ z₀ ∈ N ∧ ContDiffOn ℝ ∞ ξ N ∧ ξ z₀ = 0 ∧
      ∀ z ∈ N, 𝒢.gaugeFixing z.1 z₀.2 (𝒢.action z.1 (𝒢.expMap (ξ z)) z.2 - z₀.2) = 0 := by
  obtain ⟨Φ, hΦ, ha, hsm⟩ := exists_openPartialHomeomorph_contDiffOn_symm (gaugeFixingMap 𝒢 z₀.2) (contDiff_gaugeFixingMap h _) (0, z₀.1, z₀.2)
    (isInvertible_fderiv_gaugeFixingMap_of_isInvertible h _ _ hl)
  have hΦ0 : Φ (0, z₀.1, z₀.2) = (0, z₀.1, z₀.2) := by
    rw [hΦ]; simp [gaugeFixingMap, h.expMap_zero, h.action_one]
  have hT : ((0 : L'), z₀.1, z₀.2) ∈ Φ.target := hΦ0 ▸ Φ.map_source ha
  have hi : ContDiff ℝ ∞ fun z : ℝ × X => ((0 : L'), z) := contDiff_const.prodMk contDiff_id
  refine ⟨(fun z : ℝ × X => ((0 : L'), z)) ⁻¹' Φ.target, fun z => (Φ.symm (0, z)).1,
    Φ.open_target.preimage hi.continuous, hT, (hsm.comp hi.contDiffOn fun z hz => hz).fst, ?_, ?_⟩
  · show (Φ.symm (0, z₀.1, z₀.2)).1 = 0
    rw [← hΦ0, Φ.left_inv ha]
  · intro z hz
    have h3 := Φ.right_inv (show ((0 : L'), z) ∈ Φ.target from hz)
    rw [hΦ] at h3
    have a1 : (Φ.symm (0, z)).2 = z := congrArg Prod.snd h3
    have a2 := congrArg Prod.fst h3
    simp only [gaugeFixingMap] at a2
    rw [a1] at a2
    exact a2

end GaugeFixingInverseFunction

theorem hasSmoothLocalGaugeFixing : HasSmoothLocalGaugeFixing := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h z₀ hl =>
  GaugeFixingInverseFunction.exists_contDiffOn_gaugeFixing_action_eq_zero h z₀ hl

instance instFactHasSmoothLocalGaugeFixing : Fact HasSmoothLocalGaugeFixing := ⟨hasSmoothLocalGaugeFixing⟩

end MonopoleEquations
