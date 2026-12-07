import MonopoleEquations.ThickenedFiniteIndexSystems.RegularPerturbationTrivialThickening
import MonopoleEquations.ThickenedFiniteIndexSystems.SubmersiveLocusOpen
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ThickeningGenericity
open ParametrizedGaugeSystem RegularPerturbationExistence SurjectiveThickeningExistence

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]

theorem isCompact_and_isRegularAt_of_regular_value [Fact OperationsPreserveAdmissibility] [Fact OrbitMapOpenSeparated] [Fact OrbitDirectionsEquivariant] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hVal : 𝒢.IsAdmissible)
    {N : ℕ} (σs : Fin N → ℝ → X → Y) (O : Set (ℝ × X)) (hO : 𝒢.IsOpenInvariant O) (hOΩ : O ⊆ 𝒢.domain)
    (hP : ∀ i, 𝒢.IsEquivariantPerturbation O (σs i)) (ε δ : ℝ) (hδε : δ < ε) (h𝒯V : (𝒢.trivialThickening σs O ε).IsAdmissible) (t : ℝ)
    (K : Set (ℝ × X × RealCoordinateSpace N)) (hKc : IsCompact K)
    (hKsub : K ⊆ {z ∈ (𝒢.trivialThickening σs O ε).zeroSetOn {t} | ‖z.2.2‖ ≤ δ})
    (hKcov : ∀ z ∈ (𝒢.trivialThickening σs O ε).zeroSetOn {t}, ‖z.2.2‖ ≤ δ → ∃ g, (z.1, 𝒢.action z.1 g z.2.1, z.2.2) ∈ K)
    (hsurj : ∀ z ∈ (𝒢.trivialThickening σs O ε).zeroSet, z.1 = t → ‖z.2.2‖ ≤ δ →
      Function.Surjective ((𝒢.trivialThickening σs O ε).linearizedEquation z.1 z.2))
    {ι : Type} [Fintype ι] (V : ι → Set (ℝ × RealCoordinateSpace N)) (ψ : ι → ℝ × RealCoordinateSpace N → X × RealCoordinateSpace N)
    (hch : ∀ j, (𝒢.trivialThickening σs O ε).IsLiftedChart (V j) (ψ j))
    (hcov : ∀ z ∈ K, ∃ j, ∃ v ∈ V j, (𝒢.trivialThickening σs O ε).toOrbitSpace z = (𝒢.trivialThickening σs O ε).toOrbitSpace (v.1, ψ j v))
    (l : RealCoordinateSpace N) (hl : ‖l‖ < δ)
    (hreg : ∀ j u, (t, u) ∈ V j → (ψ j (t, u)).2 = l →
      (ContinuousLinearMap.snd ℝ X (RealCoordinateSpace N) ∘L fibreFderiv (ψ j) (t, u)).det ≠ 0)
    (Ot : Set X) (hmOt : ∀ x, x ∈ Ot ↔ (t, x) ∈ O) (σ : X → Y) (hσ : σ = fun x => -∑ i, l i • σs i t x) :
    IsCompact ((𝒢.linearPerturbationAt t σ Ot).orbitZeroSetOn (Icc 0 1)) ∧ (𝒢.linearPerturbationAt t σ Ot).IsRegularAt 1 := by
  set 𝒯 := 𝒢.trivialThickening σs O ε with h𝒯
  have hQ := ((Fact.out : OrbitMapOpenSeparated) _ _ _ _ _ 𝒯 h𝒯V).2.2.1
  have rep : ∀ z ∈ 𝒯.zeroSet, z.1 = t → ‖z.2.2‖ ≤ δ → ∃ j u, (t, u) ∈ V j ∧
      𝒯.toOrbitSpace z = 𝒯.toOrbitSpace (t, ψ j (t, u)) ∧ (ψ j (t, u)).2 = z.2.2 := by
    intro z hz hzt hn
    obtain ⟨g, hg⟩ := hKcov z ⟨hz, hzt⟩ hn
    obtain ⟨j, ⟨w₁, w₂⟩, hv, hπ⟩ := hcov _ hg
    have hπ' : 𝒯.toOrbitSpace z = 𝒯.toOrbitSpace (w₁, ψ j (w₁, w₂)) := by
      rw [← hπ]; exact Quot.sound ⟨rfl, g, rfl⟩
    obtain ⟨h1, g', h2⟩ := (hQ _ _).1 hπ'
    have hv1 : w₁ = t := h1.trans hzt
    rw [hv1] at hv hπ' h2
    refine ⟨j, w₂, hv, hπ', ?_⟩
    have h3 := congrArg Prod.snd h2
    exact h3
  obtain ⟨hOto, hOti, hσs, hσe, hσc⟩ := isOpen_and_equivariant_neg_sum_smul_perturbation 𝒢 σs O hO hP t l Ot hmOt σ hσ
  have hOtΩ : ∀ x ∈ Ot, (t, x) ∈ 𝒢.domain := fun x hx => hOΩ ((hmOt x).1 hx)
  have hadmOps := ((Fact.out : OperationsPreserveAdmissibility) X Y L L' G 𝒢 hVal).2.2.2.2 t σ Ot hOto hOti hOtΩ hσs hσe hσc
  have zc : ∀ (s : ℝ) (x : X), ‖s • l‖ < ε →
      ((s, x) ∈ (𝒢.linearPerturbationAt t σ Ot).zeroSet ↔ (t, (x, s • l)) ∈ 𝒯.zeroSet) := by
    intro s x hs
    have key : 𝒢.fieldEquation t x + s • σ x = 𝒢.fieldEquation t x - ∑ i, (s • l) i • σs i t x := by
      rw [hσ]; simp [Finset.smul_sum, smul_smul, sub_eq_add_neg]
    constructor
    · rintro ⟨⟨-, hx⟩, hF⟩
      refine ⟨⟨(hmOt x).1 hx, hs⟩, ?_⟩
      show 𝒢.fieldEquation t x - ∑ i, (s • l) i • σs i t x = 0
      rw [← key]; exact hF
    · rintro ⟨⟨hx, -⟩, hF⟩
      refine ⟨⟨trivial, (hmOt x).2 hx⟩, ?_⟩
      show 𝒢.fieldEquation t x + s • σ x = 0
      rw [key]; exact hF
  have hsl : ∀ s ∈ Icc (0 : ℝ) 1, ‖s • l‖ ≤ δ := by
    intro s hs
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hl.le
  have hcpt' : IsCompact ((𝒢.linearPerturbationAt t σ Ot).orbitZeroSetOn (Icc 0 1)) := by
    have hK'c : IsCompact ((K ×ˢ Icc (0 : ℝ) 1) ∩ {p | p.1.2.2 = p.2 • l}) :=
      (hKc.prod isCompact_Icc).inter_right (isClosed_eq (by fun_prop) (by fun_prop))
    have himg : (𝒢.linearPerturbationAt t σ Ot).orbitZeroSetOn (Icc 0 1) = (fun p : (ℝ × X × RealCoordinateSpace N) × ℝ =>
        (𝒢.linearPerturbationAt t σ Ot).toOrbitSpace (p.2, p.1.2.1)) '' ((K ×ˢ Icc (0 : ℝ) 1) ∩ {p | p.1.2.2 = p.2 • l}) := by
      ext q; constructor
      · rintro ⟨⟨s, x⟩, ⟨hz, hs⟩, rfl⟩
        have hz' := (zc s x (by linarith [hsl s hs])).1 hz
        obtain ⟨g, hg⟩ := hKcov (t, (x, s • l)) ⟨hz', rfl⟩ (hsl s hs)
        refine ⟨((t, 𝒢.action t g x, s • l), s), ⟨⟨hg, hs⟩, rfl⟩, ?_⟩
        exact (Quot.sound ⟨rfl, g, rfl⟩ :
          (𝒢.linearPerturbationAt t σ Ot).toOrbitSpace (s, x) = (𝒢.linearPerturbationAt t σ Ot).toOrbitSpace (s, 𝒢.action t g x)).symm
      · rintro ⟨⟨k, s⟩, ⟨⟨hk, hs⟩, hks⟩, rfl⟩
        obtain ⟨⟨hkZ, hkt⟩, -⟩ := hKsub hk
        have hkt' : k.1 = t := hkt
        have hks' : k.2.2 = s • l := hks
        have hk_eq : k = (t, k.2.1, s • l) := Prod.ext hkt' (Prod.ext rfl hks')
        rw [hk_eq] at hkZ
        exact ⟨(s, k.2.1), ⟨(zc s k.2.1 (by linarith [hsl s hs])).2 hkZ, hs⟩, rfl⟩
    rw [himg]
    exact hK'c.image (Continuous.comp (g := (𝒢.linearPerturbationAt t σ Ot).toOrbitSpace) continuous_quot_mk (by fun_prop))
  have hsurj1 : ∀ x, (1, x) ∈ (𝒢.linearPerturbationAt t σ Ot).zeroSet → Function.Surjective ((𝒢.linearPerturbationAt t σ Ot).linearizedEquation 1 x) := by
    intro x hx
    have hz' : (t, (x, l)) ∈ 𝒯.zeroSet := by
      have := (zc 1 x (by rw [one_smul]; linarith)).1 hx
      rwa [one_smul] at this
    obtain ⟨j, u, hu, hπ, hψl⟩ := rep _ hz' rfl hl.le
    obtain ⟨-, g, h2⟩ := (hQ _ _).1 hπ
    have h2' : ψ j (t, u) = 𝒯.action t g (x, l) := h2
    have hdet := hreg j u hu hψl
    have hb := (hch j).isBasis_fibreDeriv (t, u) hu
    have hmemZ : (t, ψ j (t, u)) ∈ 𝒯.zeroSet := (hch j).mem_zeroSet (t, u) hu
    have hmemΩ : (t, ψ j (t, u)) ∈ 𝒯.domain := hmemZ.1
    have hker : ∀ c, 𝒯.linearizedEquation t (ψ j (t, u)) (fibreFderiv (ψ j) (t, u) c) = 0 := by
      intro c
      have : fibreFderiv (ψ j) (t, u) c ∈ (𝒯.linearizedEquation t (ψ j (t, u))).ker := by
        have hb2 := hb.2
        simp only at hb2
        rw [← hb2]; exact ⟨(c, 0), by simp⟩
      exact this
    have hnl : ‖(ψ j (t, u)).2‖ ≤ δ := by rw [hψl]; exact hl.le
    have hs1 := surjective_comp_inl_of_det_ne_zero _ _ (hsurj _ hmemZ rfl hnl) hker hdet
    rw [h2'] at hmemΩ hs1
    have hDF := linearizedEquation_trivialThickening_comp_inl 𝒢 σs O ε h𝒯V (x := 𝒢.action t g x) (l := l) hmemΩ
    have hs2 : Function.Surjective
        (fderiv ℝ (fun y => 𝒢.fieldEquation t y - ∑ i, l i • σs i t y) (𝒢.action t g x)) := by
      rw [← hDF]; exact hs1
    have hfun : (fun y => 𝒢.fieldEquation t y + (1 : ℝ) • σ y) = fun y => 𝒢.fieldEquation t y - ∑ i, l i • σs i t y := by
      funext y; rw [hσ]; simp [sub_eq_add_neg]
    have hs3 : Function.Surjective ((𝒢.linearPerturbationAt t σ Ot).linearizedEquation 1 ((𝒢.linearPerturbationAt t σ Ot).action 1 g x)) := by
      show Function.Surjective (fderiv ℝ (fun y => 𝒢.fieldEquation t y + (1 : ℝ) • σ y) (𝒢.action t g x))
      rw [hfun]; exact hs2
    exact surjective_linearizedEquation_of_surjective_at_action (𝒢.linearPerturbationAt t σ Ot) hadmOps.1 hx.1 g hs3
  have hfin : ((𝒢.linearPerturbationAt t σ Ot).orbitZeroSetOn {1}).Finite := by
    have hK1c : IsCompact (K ∩ {k | k.2.2 = l}) :=
      hKc.inter_right (isClosed_eq (by fun_prop) continuous_const)
    have hsub : (𝒢.linearPerturbationAt t σ Ot).orbitZeroSetOn {1} ⊆
        (fun k : ℝ × X × RealCoordinateSpace N => (𝒢.linearPerturbationAt t σ Ot).toOrbitSpace (1, k.2.1)) '' (K ∩ {k | k.2.2 = l}) := by
      rintro _ ⟨⟨s, x⟩, ⟨hz, hs⟩, rfl⟩
      have hs' : s = 1 := hs
      subst hs'
      have hz' := (zc 1 x (by rw [one_smul]; linarith)).1 hz
      rw [one_smul] at hz'
      obtain ⟨g, hg⟩ := hKcov (t, (x, l)) ⟨hz', rfl⟩ hl.le
      exact ⟨(t, 𝒢.action t g x, l), ⟨hg, rfl⟩, (Quot.sound ⟨rfl, g, rfl⟩).symm⟩
    refine (finite_image_of_isCompact_of_locally_constant _ hK1c _ ?_).subset hsub
    intro k hk
    obtain ⟨hkK, hkl⟩ := hk
    have hkl' : k.2.2 = l := hkl
    obtain ⟨⟨hkZ, hkt⟩, hkn⟩ := hKsub hkK
    have hkt' : k.1 = t := hkt
    obtain ⟨j, u, hu, hπ, hψl⟩ := rep k hkZ hkt' hkn
    have hdet := hreg j u hu (hψl.trans hkl')
    obtain ⟨hcd, hfd⟩ := contDiffAt_and_hasFDerivAt_snd_fibre (V j) (ψ j) (hch j).isOpen (hch j).contDiffOn t u hu
    obtain ⟨U, hUo, huU, hinj⟩ := exists_injOn_of_det_ne_zero _ u hcd _ hfd hdet
    obtain ⟨O', hO'o, hO'img⟩ := (hch j).exists_isOpen_image_eq_inter (V j ∩ Prod.snd ⁻¹' U) inter_subset_left
      ((hch j).isOpen.inter (hUo.preimage continuous_snd))
    refine ⟨𝒯.toOrbitSpace ⁻¹' O', (hO'o.preimage continuous_quot_mk).mem_nhds ?_, ?_⟩
    · have : 𝒯.toOrbitSpace (t, ψ j (t, u)) ∈ O' ∩ 𝒯.orbitZeroSet := by
        rw [← hO'img]; exact ⟨(t, u), ⟨hu, huU⟩, rfl⟩
      show 𝒯.toOrbitSpace k ∈ O'
      rw [hπ]; exact this.1
    · intro k' hk'O hk'1
      obtain ⟨hk'K, hk'l⟩ := hk'1
      have hk'l' : k'.2.2 = l := hk'l
      obtain ⟨⟨hk'Z, hk't⟩, -⟩ := hKsub hk'K
      have hk't' : k'.1 = t := hk't
      have hmem : 𝒯.toOrbitSpace k' ∈ O' ∩ 𝒯.orbitZeroSet := ⟨hk'O, k', hk'Z, rfl⟩
      rw [← hO'img] at hmem
      obtain ⟨⟨w₁, w₂⟩, ⟨hvV, hvU⟩, hv⟩ := hmem
      obtain ⟨h1, g1, h2⟩ := (hQ _ _).1 hv.symm
      have hv1 : w₁ = t := h1.trans hk't'
      have h2' : ψ j (w₁, w₂) = 𝒯.action k'.1 g1 k'.2 := h2
      rw [hv1] at h2' hv
      have hv2 : (ψ j (t, w₂)).2 = (ψ j (t, u)).2 := by
        rw [h2', hψl, hkl']; exact hk'l'
      have hvu : w₂ = u := hinj hvU huU hv2
      rw [hvu] at hv
      have hππ : 𝒯.toOrbitSpace k' = 𝒯.toOrbitSpace k := by rw [hπ]; exact hv.symm
      obtain ⟨-, g2, h3⟩ := (hQ _ _).1 hππ.symm
      have h3' : k'.2 = 𝒯.action k.1 g2 k.2 := h3
      have h4 : k'.2.1 = 𝒢.action t g2 k.2.1 := by rw [h3', hkt']; rfl
      show (𝒢.linearPerturbationAt t σ Ot).toOrbitSpace (1, k'.2.1) = (𝒢.linearPerturbationAt t σ Ot).toOrbitSpace (1, k.2.1)
      rw [h4]; exact (Quot.sound ⟨rfl, g2, rfl⟩).symm
  exact ⟨hcpt', hfin, hsurj1⟩

end ThickeningGenericity
end MonopoleEquations
