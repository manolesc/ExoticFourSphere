import MonopoleEquations.ThickenedFiniteIndexSystems.SliceDeterminantSign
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

theorem perturb_signedZeroCount_eq_linearPerturbationAt [Fact OrthonormalFrameProperties] [Fact ThickenedModelDerivDetSign] [Fact SignedZeroCountEqSumSigns] [Fact ThickeningIsAdmissible] [Fact OrbitMapOpenSeparated]
    [Fact OperationsPreserveAdmissibility] [Fact KernelSectionCalculus] (hR : 𝒢.InvariantOrientation 0 R) (hA : 𝒢.AdmitsCutoffPerturbation) (h𝒢 : 𝒢.IsAdmissible) (hΘ : Θ.IsSmoothEquivariantSurjectiveFiniteKernel 𝒢 r) (hK : Θ.IsThickenedModel 𝒢 R D W K cen ψ fr)
    {O : Set (ℝ × X)} {τ : ℝ → X → Λ} {χ : (Θ.toGaugeSystem 𝒢).orbitZeroSet → ℝ} {σ : K.chartIndexType → (Θ.toGaugeSystem 𝒢).orbitZeroSet → StandardInnerSpace r}
    (h : K.IsCompactSupportSection σ) {a : ℝ} {O' : Set X} (hτ : Θ.IsEquivariantKernelSection 𝒢 O τ) (hcut : Θ.IsCutoffSectionCoordinates 𝒢 K ψ fr τ χ σ)
    (hOO : ∀ x ∈ O', (a, x) ∈ O)
    (ho : IsOpen O') (hinv : ∀ x g, x ∈ O' → 𝒢.action a g x ∈ O')
    (hZ : ∀ y ∈ (K.perturb σ h).sliceZeros a, (∀ᶠ y' in 𝓝 y, χ y' = 1) ∧
      ∀ w, y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace w → w.2.1 ∈ O')
    (hF : ∀ x ∈ O', 𝒢.fieldEquation a x = Θ.perturbation a x (τ a x) → (a, x, τ a x) ∈ (Θ.toGaugeSystem 𝒢).domain ∧
      ∀ y : (Θ.toGaugeSystem 𝒢).orbitZeroSet, y.1 = (Θ.toGaugeSystem 𝒢).toOrbitSpace (a, x, τ a x) → χ y = 1)
    (hreg : (𝒢.linearPerturbationAt a (fun x => -Θ.perturbation a x (τ a x)) O').IsRegularAt 1) :
    (K.perturb σ h).IsRegularSlice a ∧ (K.perturb σ h).signedZeroCount a = (𝒢.linearPerturbationAt a (fun x => -Θ.perturbation a x (τ a x)) O').signedZeroCount (fun _ => R a) 1 := by
  have hgood := linearPerturbationAt_isOrientedIndexZero h𝒢 hΘ hR hA hτ ho hinv hOO
  have hE := (Fact.out : ThickeningIsAdmissible) X Y L L' G 𝒢 h𝒢 Λ H Θ r hΘ
  have hq := ((Fact.out : OrbitMapOpenSeparated) _ _ _ _ _ (Θ.toGaugeSystem 𝒢) hE.1).2.2.1
  have hqf := ((Fact.out : OrbitMapOpenSeparated) _ _ _ _ _ _ hgood.isAdmissible).2.2.1
  have hCS := ((Fact.out : SignedZeroCountEqSumSigns) X Y L L' G _ _ hgood 1).1
  have hex : ∀ y : (Θ.toGaugeSystem 𝒢).orbitZeroSet, ∃ w, w ∈ (Θ.toGaugeSystem 𝒢).zeroSet ∧ (Θ.toGaugeSystem 𝒢).toOrbitSpace w = y.1 := fun y => y.2
  choose w hwZ hw using hex
  let e : (Θ.toGaugeSystem 𝒢).orbitZeroSet → (𝒢.linearPerturbationAt a (fun x => -Θ.perturbation a x (τ a x)) O').OrbitSpace := fun y => (𝒢.linearPerturbationAt a (fun x => -Θ.perturbation a x (τ a x)) O').toOrbitSpace (1, (w y).2.1)
  have he : ∀ y ∈ (K.perturb σ h).sliceZeros a,
      e y = (𝒢.linearPerturbationAt a (fun x => -Θ.perturbation a x (τ a x)) O').toOrbitSpace (1, (ψ (K.chartIndexAt y) (K.chart (K.chartIndexAt y) y)).1) := by
    intro y hy
    obtain ⟨hv1, hsym, -⟩ := fieldEquation_eq_perturbation_of_mem_perturb_sliceZeros h𝒢 hΘ hK h hτ hcut hOO hZ hy
    have hwy := hw y
    rw [hsym] at hwy
    obtain ⟨h1, g, hg⟩ := (hq _ _).1 hwy
    have hx : (ψ (K.chartIndexAt y) (K.chart (K.chartIndexAt y) y)).1 = 𝒢.action (w y).1 g (w y).2.1 := congrArg Prod.fst hg
    have h1' : a = (w y).1 := h1
    rw [← h1'] at hx
    exact (hqf _ _).2 ⟨rfl, g, hx⟩
  have hbij : Set.BijOn e ((K.perturb σ h).sliceZeros a) ((𝒢.linearPerturbationAt a (fun x => -Θ.perturbation a x (τ a x)) O').orbitZeroSetOn {1}) := by
    refine ⟨fun y hy => ?_, fun y hy y' hy' hyy => ?_, fun q hq' => ?_⟩
    · rw [he y hy]
      obtain ⟨hfz, -⟩ := sign_sliceDetFDeriv_eq_relativeSign hR h𝒢 hΘ hK h hτ hcut hOO hZ hgood hreg hy
      exact ⟨_, ⟨hfz, rfl⟩, rfl⟩
    · have hyy' := hyy
      rw [he y hy, he y' hy'] at hyy'
      obtain ⟨-, g, hg⟩ := (hqf _ _).1 hyy'
      obtain ⟨hv1, hsym, hx0, hξ, -⟩ := fieldEquation_eq_perturbation_of_mem_perturb_sliceZeros h𝒢 hΘ hK h hτ hcut hOO hZ hy
      obtain ⟨hv1', hsym', hx0', hξ', -⟩ := fieldEquation_eq_perturbation_of_mem_perturb_sliceZeros h𝒢 hΘ hK h hτ hcut hOO hZ hy'
      apply Subtype.ext
      rw [hsym, hsym']
      refine (hq _ _).2 ⟨rfl, g, ?_⟩
      have hg' : (ψ (K.chartIndexAt y') (K.chart (K.chartIndexAt y') y')).1 =
          𝒢.action a g (ψ (K.chartIndexAt y) (K.chart (K.chartIndexAt y) y)).1 := hg
      refine Prod.ext hg' ?_
      show (ψ (K.chartIndexAt y') (K.chart (K.chartIndexAt y') y')).2 = Θ.extensionAction g (ψ (K.chartIndexAt y) (K.chart (K.chartIndexAt y) y)).2
      rw [hξ', hξ, hg', hτ.map_action a _ g (hOO _ hx0)]
    · obtain ⟨⟨t, x⟩, ⟨hz, hz1⟩, rfl⟩ := hq'
      obtain rfl : t = 1 := hz1
      obtain ⟨hx, hFx⟩ := (mem_zeroSet_linearPerturbationAt_one_iff τ a O' x).1 hz
      obtain ⟨y, hy, hyπ⟩ := exists_mem_perturb_sliceZeros_of_fieldEquation_eq h𝒢 hΘ hK h hτ hcut hOO hinv hF hx hFx
      refine ⟨y, hy, ?_⟩
      show e y = _
      rw [he y hy]
      obtain ⟨hv1, hsym, -⟩ := fieldEquation_eq_perturbation_of_mem_perturb_sliceZeros h𝒢 hΘ hK h hτ hcut hOO hZ hy
      rw [hsym] at hyπ
      obtain ⟨-, g, hg⟩ := (hq _ _).1 hyπ.symm
      have hx0 : (ψ (K.chartIndexAt y) (K.chart (K.chartIndexAt y) y)).1 = 𝒢.action a g x := congrArg Prod.fst hg
      exact ((hqf (1, x) (1, (ψ (K.chartIndexAt y) (K.chart (K.chartIndexAt y) y)).1)).2 ⟨rfl, g, hx0⟩).symm
  refine ⟨⟨Set.Finite.of_finite_image (hbij.image_eq.symm ▸ hreg.1) hbij.injOn,
    fun y hy => (sign_sliceDetFDeriv_eq_relativeSign hR h𝒢 hΘ hK h hτ hcut hOO hZ hgood hreg hy).2.1⟩, ?_⟩
  unfold FibredBundleSection.signedZeroCount ParametrizedGaugeSystem.signedZeroCount
  refine finsum_mem_eq_of_bijOn e hbij fun y hy => ?_
  obtain ⟨hfz, -, hsg⟩ := sign_sliceDetFDeriv_eq_relativeSign hR h𝒢 hΘ hK h hτ hcut hOO hZ hgood hreg hy
  rw [he y hy]
  change (SignType.sign ((K.perturb σ h).sliceDetFDeriv (K.chartIndexAt y) y) : ℤ) = _
  rw [hsg]
  rcases relativeSign_eq_one_or_neg_one (R a) (((𝒢.linearPerturbationAt a (fun x => -Θ.perturbation a x (τ a x)) O').deformationOperator 1 (ψ (K.chartIndexAt y) (K.chart (K.chartIndexAt y) y)).1).prod 0) with hs | hs
  · rw [hs, if_pos]
    intro x hx hπ
    obtain ⟨-, g, hg⟩ := (hqf _ _).1 hπ
    have hg' : (ψ (K.chartIndexAt y) (K.chart (K.chartIndexAt y) y)).1 = 𝒢.action a g x := hg
    have h2 := (hCS x g hx (hreg.2 x hx)).2
    rw [← hs, hg']
    exact h2.symm
  · rw [hs, if_neg]
    intro hall
    have h3 := hall _ hfz rfl
    rw [hs] at h3
    norm_num at h3

end LinearPerturbationZeroCount
end MonopoleEquations
