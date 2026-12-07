import MonopoleEquations.ThickenedFiniteIndexSystems.LinearPerturbationZeroSet
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace LinearPerturbationZeroCount
open ParametrizedGaugeSystem EquivariantKernelBundle

variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace H]
  {𝒢 : ParametrizedGaugeSystem X Y L L' G} {Θ : EquivariantKernelBundle X Y G Λ H} {r : ℕ} {R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0}
  {D : Set (ℝ × X × Λ)} {W : ℝ × X × Λ → Set (ℝ × X × Λ)} {K : FibredBundleSection r (Θ.toGaugeSystem 𝒢).orbitZeroSet}
  {cen : K.chartIndexType → ℝ × X × Λ} {ψ : K.chartIndexType → ℝ × RealCoordinateSpace r → X × Λ} {fr : K.chartIndexType → ℝ × RealCoordinateSpace r → RealCoordinateSpace r →L[ℝ] Λ}

theorem mem_perturb_sliceZeros_iff {σ : K.chartIndexType → (Θ.toGaugeSystem 𝒢).orbitZeroSet → StandardInnerSpace r} (h : K.IsCompactSupportSection σ) {a : ℝ} {y : (Θ.toGaugeSystem 𝒢).orbitZeroSet} :
    y ∈ (K.perturb σ h).sliceZeros a ↔ K.time y = a ∧ K.localSection (K.chartIndexAt y) y + σ (K.chartIndexAt y) y = 0 := Iff.rfl

theorem chart_chartIndex_self_spec (y : (Θ.toGaugeSystem 𝒢).orbitZeroSet) : y ∈ (K.chart (K.chartIndexAt y)).source ∧
    K.chart (K.chartIndexAt y) y ∈ (K.chart (K.chartIndexAt y)).target ∧ (K.chart (K.chartIndexAt y)).symm (K.chart (K.chartIndexAt y) y) = y ∧
    (K.chart (K.chartIndexAt y) y).1 = K.time y :=
  have hy := (K.exists_mem_chart_source y).choose_spec
  ⟨hy, (K.chart _).map_source hy, (K.chart _).left_inv hy, K.chart_fst_eq_time _ y hy⟩

theorem fieldEquation_eq_perturbation_of_mem_perturb_sliceZeros [Fact OrthonormalFrameProperties] (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (hK : Θ.IsThickenedModel 𝒢 R D W K cen ψ fr)
    {O : Set (ℝ × X)} {τ : ℝ → X → Λ} {χ : (Θ.toGaugeSystem 𝒢).orbitZeroSet → ℝ} {σ : K.chartIndexType → (Θ.toGaugeSystem 𝒢).orbitZeroSet → StandardInnerSpace r}
    (h : K.IsCompactSupportSection σ) {a : ℝ} {O' : Set X} (hτ : Θ.IsEquivariantKernelSection 𝒢 O τ) (hcut : Θ.IsCutoffSectionCoordinates 𝒢 K ψ fr τ χ σ)
    (hOO : ∀ x ∈ O', (a, x) ∈ O)
    (hZ : ∀ y ∈ (K.perturb σ h).sliceZeros a, (∀ᶠ y' in 𝓝 y, χ y' = 1) ∧
      ∀ w, y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace w → w.2.1 ∈ O')
    {y : (Θ.toGaugeSystem 𝒢).orbitZeroSet} (hy : y ∈ (K.perturb σ h).sliceZeros a) :
    (K.chart (K.chartIndexAt y) y).1 = a ∧ y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace (a, ψ (K.chartIndexAt y) (K.chart (K.chartIndexAt y) y)) ∧
      (ψ (K.chartIndexAt y) (K.chart (K.chartIndexAt y) y)).1 ∈ O' ∧
      (ψ (K.chartIndexAt y) (K.chart (K.chartIndexAt y) y)).2 = τ a (ψ (K.chartIndexAt y) (K.chart (K.chartIndexAt y) y)).1 ∧
      𝒢.fieldEquation a (ψ (K.chartIndexAt y) (K.chart (K.chartIndexAt y) y)).1 =
        Θ.perturbation a (ψ (K.chartIndexAt y) (K.chart (K.chartIndexAt y) y)).1 (τ a (ψ (K.chartIndexAt y) (K.chart (K.chartIndexAt y) y)).1) := by
  obtain ⟨hsrc, hv, hsy, hvt⟩ := chart_chartIndex_self_spec (K := K) y
  obtain ⟨ht, hs⟩ := (mem_perturb_sliceZeros_iff h).1 hy
  set i := K.chartIndexAt y
  set v := K.chart i y
  have hv1 : v.1 = a := hvt.trans ht
  have hsym : y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace (a, ψ i v) := by
    have := hK.chart_symm_eq i v hv; rw [hsy, hv1] at this; exact this
  obtain ⟨hχ, hO'⟩ := hZ y hy
  have hx0 : (ψ i v).1 ∈ O' := hO' _ hsym
  have hχy : χ y = 1 := hχ.self_of_nhds
  have hσ := hcut i v hv
  rw [hsy, hχy, one_smul, hv1] at hσ
  have hsv := hK.frame_localSection_eq i v hv
  rw [hsy] at hsv
  have hseq : K.localSection i y = Θ.frameCoordinates a (fr i v) (τ a (ψ i v).1) := by
    rw [hσ] at hs; exact add_neg_eq_zero.1 hs
  have hfr := (hK.framedChart i).isOrthonormalKernelFrame v hv
  rw [hv1] at hfr
  have hOΘ : (a, (ψ i v).1) ∈ Θ.domain := hτ.subset_domain (hOO _ hx0)
  have hFE := ((Fact.out : OrthonormalFrameProperties) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ).2.1 a _ (fr i v) hOΘ hfr
  have hker := hτ.kernelOperator_apply_eq_zero a _ (hOO _ hx0)
  have hξ : (ψ i v).2 = τ a (ψ i v).1 := by
    rw [← hsv, hseq]; exact (hFE.2.1 _ hker).1
  have hmem := (hK.framedChart i).isLiftedChart.mem_zeroSet v hv
  rw [hv1] at hmem
  have hZ' : (a, (ψ i v).1, (ψ i v).2) ∈ (Θ.toGaugeSystem 𝒢).zeroSet := hmem
  refine ⟨hv1, hsym, hx0, hξ, ?_⟩
  have := (mem_toGaugeSystem_zeroSet_iff.1 hZ').2.1
  rwa [hξ] at this

theorem exists_mem_perturb_sliceZeros_of_fieldEquation_eq [Fact OrthonormalFrameProperties] [Fact ThickeningIsAdmissible] [Fact OrbitMapOpenSeparated] (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (hK : Θ.IsThickenedModel 𝒢 R D W K cen ψ fr)
    {O : Set (ℝ × X)} {τ : ℝ → X → Λ} {χ : (Θ.toGaugeSystem 𝒢).orbitZeroSet → ℝ} {σ : K.chartIndexType → (Θ.toGaugeSystem 𝒢).orbitZeroSet → StandardInnerSpace r}
    (h : K.IsCompactSupportSection σ) {a : ℝ} {O' : Set X} (hτ : Θ.IsEquivariantKernelSection 𝒢 O τ) (hcut : Θ.IsCutoffSectionCoordinates 𝒢 K ψ fr τ χ σ)
    (hOO : ∀ x ∈ O', (a, x) ∈ O)
    (hinv : ∀ x g, x ∈ O' → 𝒢.action a g x ∈ O')
    (hF : ∀ x ∈ O', 𝒢.fieldEquation a x = Θ.perturbation a x (τ a x) → (a, x, τ a x) ∈ (Θ.toGaugeSystem 𝒢).domain ∧
      ∀ y : (Θ.toGaugeSystem 𝒢).orbitZeroSet, y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace (a, x, τ a x) → χ y = 1)
    {x : X} (hx : x ∈ O') (hFx : 𝒢.fieldEquation a x = Θ.perturbation a x (τ a x)) :
    ∃ y ∈ (K.perturb σ h).sliceZeros a, y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace (a, x, τ a x) := by
  obtain ⟨hΩ, hχ⟩ := hF x hx hFx
  have hE := (Fact.out : ThickeningIsAdmissible) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ
  have hq := ((Fact.out : OrbitMapOpenSeparated) _ _ _ _ _ (Θ.toGaugeSystem 𝒢) hE.1).2.2.1
  have hz : (a, x, τ a x) ∈ (Θ.toGaugeSystem 𝒢).zeroSet := mem_toGaugeSystem_zeroSet_iff.2 ⟨hΩ, hFx, hτ.kernelOperator_apply_eq_zero a x (hOO x hx)⟩
  obtain ⟨y, hy⟩ : ∃ y : (Θ.toGaugeSystem 𝒢).orbitZeroSet, y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace (a, x, τ a x) := ⟨⟨_, _, hz, rfl⟩, rfl⟩
  refine ⟨y, (mem_perturb_sliceZeros_iff h).2 ⟨hK.time_eq y _ hy, ?_⟩, hy⟩
  obtain ⟨hsrc, hv, hsy, hvt⟩ := chart_chartIndex_self_spec (K := K) y
  set i := K.chartIndexAt y
  set v := K.chart i y
  have hsym := hK.chart_symm_eq i v hv
  rw [hsy, hy] at hsym
  obtain ⟨hv1, g, hg⟩ := (hq (a, x, τ a x) (v.1, ψ i v)).1 hsym
  have hx0 : (ψ i v).1 = 𝒢.action a g x := congrArg Prod.fst hg
  have hξ0 : (ψ i v).2 = Θ.extensionAction g (τ a x) := congrArg Prod.snd hg
  have hx0O : (ψ i v).1 ∈ O' := hx0 ▸ hinv x g hx
  have hξ : (ψ i v).2 = τ a (ψ i v).1 := by rw [hξ0, hx0, hτ.map_action a x g (hOO x hx)]
  have hv1' : v.1 = a := hv1
  have hσ := hcut i v hv
  rw [hsy, hχ y hy, one_smul, hv1'] at hσ
  have hsv := hK.frame_localSection_eq i v hv
  rw [hsy] at hsv
  have hfr := (hK.framedChart i).isOrthonormalKernelFrame v hv
  rw [hv1'] at hfr
  have hOΘ : (a, (ψ i v).1) ∈ Θ.domain := hτ.subset_domain (hOO _ hx0O)
  have hFE := ((Fact.out : OrthonormalFrameProperties) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ).2.1 a _ (fr i v) hOΘ hfr
  have hco : K.localSection i y = Θ.frameCoordinates a (fr i v) (τ a (ψ i v).1) := by
    calc K.localSection i y = (Θ.frameCoordinates a (fr i v) ∘L fr i v) (K.localSection i y) := by rw [hFE.1]; rfl
      _ = _ := by rw [ContinuousLinearMap.comp_apply, hsv, hξ]
  rw [hσ, hco, add_neg_cancel]

end LinearPerturbationZeroCount
end MonopoleEquations
