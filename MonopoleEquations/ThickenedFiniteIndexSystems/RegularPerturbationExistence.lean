import MonopoleEquations.ThickenedFiniteIndexSystems.RegularPerturbationTrivialThickening
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem RegularPerturbationExistence

namespace RegularPerturbationExistence
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L] [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]

theorem exists_regular_linearPerturbationAt [Fact ExistsTransverseTrivialThickening] [Fact TrivialThickeningPreservesAdmissibility] [Fact BasisSignWellDefined] [Fact HasLiftedCharts] [Fact OperationsPreserveAdmissibility] [Fact OrbitMapOpenSeparated]
    [Fact OrbitDirectionsEquivariant] (𝒢 : ParametrizedGaugeSystem X Y L L' G) (R : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (hR : 𝒢.IsOrientedIndexZero R) (t : ℝ)
    (hcpt : IsCompact (𝒢.orbitZeroSetOn {t})) : ∃ (σ : X → Y) (O : Set X), IsOpen O ∧
    (∀ x g, x ∈ O → 𝒢.action t g x ∈ O) ∧ (∀ x ∈ O, (t, x) ∈ 𝒢.domain) ∧ (∀ x, (t, x) ∈ 𝒢.zeroSet → x ∈ O) ∧
    ContDiffOn ℝ ∞ σ O ∧ (∀ x g, x ∈ O → σ (𝒢.action t g x) = 𝒢.equationAction g (σ x)) ∧
    (∀ x ∈ O, IsFiniteRankLimit (fderiv ℝ σ x)) ∧
    IsCompact ((𝒢.linearPerturbationAt t σ O).orbitZeroSetOn (Icc 0 1)) ∧ (𝒢.linearPerturbationAt t σ O).IsRegularAt 1 := by
  have hVal := hR.isAdmissible
  obtain ⟨N, σs, O, ε, -, hε, hO, hOΩ, hZO, hP, -, hsurj, hK⟩ :=
    (Fact.out : ExistsTransverseTrivialThickening) X Y L L' G 𝒢 hVal hR.cutoffPerturbable {t} (fun _ => univ) isCompact_singleton hcpt
      (fun _ => univ_mem)
  set 𝒯 := 𝒢.trivialThickening σs O ε with h𝒯
  obtain ⟨K, hKc, hKsub, hKcov⟩ := hK (ε / 2) (by linarith)
  have hTV := (Fact.out : TrivialThickeningPreservesAdmissibility) X Y L L' G 𝒢 N σs O ε hO hOΩ hP
  have h𝒯V : 𝒯.IsAdmissible := (hTV.2 hVal).1
  have h𝒯O : 𝒯.InvariantOrientation N (trivialThickeningOrientation R N) := ((hTV.2 hVal).2.2 R hR.invariantOrientation).1
  have hQ := ((Fact.out : OrbitMapOpenSeparated) _ _ _ _ _ 𝒯 h𝒯V).2.2.1
  obtain ⟨ι, _, V, ψ, hch, hcov⟩ := exists_finite_liftedChart_cover 𝒯 h𝒯V h𝒯O K hKc (fun z hz => (hKsub hz).1.1)
    (fun z hz => hsurj z (hKsub hz).1.1.1)
  obtain ⟨l, hl, hreg⟩ := exists_small_regular_value_of_finite_charts V ψ (fun j => (hch j).isOpen) (fun j => (hch j).contDiffOn) t (ε / 2)
    (by linarith)
  have rep : ∀ z ∈ 𝒯.zeroSet, z.1 = t → ‖z.2.2‖ ≤ ε / 2 → ∃ j u, (t, u) ∈ V j ∧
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
  obtain ⟨Ot, hOt⟩ : ∃ Ot : Set X, Ot = {x | (t, x) ∈ O} := ⟨_, rfl⟩
  have hmOt : ∀ x, x ∈ Ot ↔ (t, x) ∈ O := by intro x; rw [hOt]; rfl
  obtain ⟨σ, hσ⟩ : ∃ σ : X → Y, σ = fun x => -∑ i, l i • σs i t x := ⟨_, rfl⟩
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
  have hsl : ∀ s ∈ Icc (0 : ℝ) 1, ‖s • l‖ ≤ ε / 2 := by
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
    have hmemΩ : (t, ψ j (t, u)) ∈ 𝒯.domain := ((hch j).mem_zeroSet (t, u) hu).1
    have hker : ∀ c, 𝒯.linearizedEquation t (ψ j (t, u)) (fibreFderiv (ψ j) (t, u) c) = 0 := by
      intro c
      have : fibreFderiv (ψ j) (t, u) c ∈ (𝒯.linearizedEquation t (ψ j (t, u))).ker := by
        have hb2 := hb.2
        simp only at hb2
        rw [← hb2]; exact ⟨(c, 0), by simp⟩
      exact this
    have hs1 := surjective_comp_inl_of_det_ne_zero _ _ (hsurj _ hmemΩ) hker hdet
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
  exact ⟨σ, Ot, hOto, hOti, hOtΩ, fun x hx => (hmOt x).2 (hZO ⟨hx, rfl⟩), hσs, hσe, hσc, hcpt',
    hfin, hsurj1⟩

end RegularPerturbationExistence

theorem existsRegularLinearPerturbation_holds [Fact ExistsTransverseTrivialThickening] [Fact TrivialThickeningPreservesAdmissibility] [Fact BasisSignWellDefined] [Fact HasLiftedCharts] [Fact OperationsPreserveAdmissibility]
    [Fact OrbitMapOpenSeparated] [Fact OrbitDirectionsEquivariant] : ExistsRegularLinearPerturbation := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 R hR t hcpt
  exact RegularPerturbationExistence.exists_regular_linearPerturbationAt 𝒢 R hR t hcpt

instance instFactDegreeInvariantUnderFreezing
    [Fact ExistsTransverseTrivialThickening] [Fact TrivialThickeningPreservesAdmissibility] [Fact BasisSignWellDefined] [Fact HasLiftedCharts] [Fact OperationsPreserveAdmissibility] [Fact OrbitMapOpenSeparated]
    [Fact OrbitDirectionsEquivariant] : Fact ExistsRegularLinearPerturbation := ⟨existsRegularLinearPerturbation_holds⟩

end MonopoleEquations
