import MonopoleEquations.NeckMetricEstimates.ScaledChart
import MonopoleEquations.NeckMetricEstimates.FrameAndBoundCalculus
open scoped ContDiff Topology Real RealInnerProductSpace ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace ChartMultiplicity
open HolomorphicMapRealForm

theorem realFourSpaceToComplexPair_injective : Function.Injective realFourSpaceToComplexPair := Function.LeftInverse.injective complexPairToRealFourSpace_realFourSpaceToComplexPair

theorem realFourSpaceToComplexPair_add (x y : RealFourSpace) : realFourSpaceToComplexPair (x + y) = realFourSpaceToComplexPair x + realFourSpaceToComplexPair y := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [realFourSpaceToComplexPair]

theorem torusLattice_add (g : GluingData) (j k j' k' : ℤ) : g.torusLattice (j + j') (k + k') = g.torusLattice j k + g.torusLattice j' k' := by
  simp only [GluingData.torusLattice]; push_cast; ring
theorem torusLattice_neg (g : GluingData) (j k : ℤ) : g.torusLattice (-j) (-k) = -g.torusLattice j k := by
  simp only [GluingData.torusLattice]; push_cast; ring
theorem torusLattice_zero (g : GluingData) : g.torusLattice 0 0 = 0 := by simp [GluingData.torusLattice]

theorem deckRelated_iff (K : BubblingData) (x x' : RealFourSpace) : K.DeckRelated x x' ↔
    ∃ j k m : ℤ, realFourSpaceToComplexPair x' = realFourSpaceToComplexPair x + ((m : ℂ) * (2 * π * Complex.I), K.gluing.torusLattice j k) := by
  constructor
  · rintro ⟨j, k, m, h⟩
    exact ⟨j, k, m, by rw [h, BubblingData.deckTranslation, realFourSpaceToComplexPair_add, realFourSpaceToComplexPair_complexPairToRealFourSpace]⟩
  · rintro ⟨j, k, m, h⟩
    exact ⟨j, k, m, realFourSpaceToComplexPair_injective (by rw [BubblingData.deckTranslation, realFourSpaceToComplexPair_add, realFourSpaceToComplexPair_complexPairToRealFourSpace, h])⟩

theorem deckRelated_equivalence (K : BubblingData) : Equivalence K.DeckRelated where
  refl x := (deckRelated_iff K x x).2 ⟨0, 0, 0, by simp [torusLattice_zero]⟩
  symm := by
    intro x y h
    obtain ⟨j, k, m, h⟩ := (deckRelated_iff K x y).1 h
    refine (deckRelated_iff K y x).2 ⟨-j, -k, -m, ?_⟩
    rw [h, torusLattice_neg]; refine Prod.ext ?_ ?_ <;> simp
  trans := by
    intro x y z h1 h2
    obtain ⟨j, k, m, h1⟩ := (deckRelated_iff K x y).1 h1
    obtain ⟨j', k', m', h2⟩ := (deckRelated_iff K y z).1 h2
    refine (deckRelated_iff K x z).2 ⟨j + j', k + k', m + m', ?_⟩
    rw [h2, h1, torusLattice_add]; refine Prod.ext ?_ ?_ <;> simp <;> ring

theorem deckRelated_of_quot_mk_eq (K : BubblingData) {x y : RealFourSpace} (h : Quot.mk K.DeckRelated x = Quot.mk K.DeckRelated y) : K.DeckRelated x y :=
  (deckRelated_equivalence K).eqvGen_iff.1 (Quot.eqvGen_exact h)

theorem norm_realFourSpaceToComplexPair_snd_le (v : RealFourSpace) : ‖(realFourSpaceToComplexPair v).2‖ ≤ ‖v‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [realFourSpaceToComplexPair, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

theorem abs_apply_one_le_norm (v : RealFourSpace) : |v 1| ≤ ‖v‖ := by
  simpa using PiLp.norm_apply_le v 1

def chartFirstCoordNonlinear (I : ScaledChart) (η : ℂ) : ℂ :=
  (realFourSpaceToComplexPair I.center).1 - (I.phaseMap (I.initialParameter, η) - I.phaseMap (I.initialParameter, 0)) - ((I.localKappa η - I.localKappa 0 : ℝ) : ℂ) * Complex.I

theorem realFourSpaceToComplexPair_chartMap (I : ScaledChart) (ξ : RealFourSpace) : realFourSpaceToComplexPair (I.chartMap ξ) =
    (chartFirstCoordNonlinear I (I.scale * (realFourSpaceToComplexPair ξ).2) + (I.scale : ℂ) * I.centerHeight * (realFourSpaceToComplexPair ξ).1, I.complexChart (I.scale * (realFourSpaceToComplexPair ξ).2)) := by
  simp only [ScaledChart.chartMap, Function.comp, BubblingData.baseMapLift, ScaledChart.localChart, realFourSpaceToComplexPair_complexPairToRealFourSpace, chartFirstCoordNonlinear]
  exact Prod.ext (by ring) rfl

theorem encard_ball_inter_chartMap_fibre_le (I : ScaledChart) (hr : 0 < I.scale) (hr1 : I.scale ≤ 1) (ha : 0 < I.centerHeight)
    (hm : ∀ ξ, ∃ T : Finset ℂ, (T.card : ℝ) ≤ I.slope ∧
      ∀ ξ' ∈ ball (0 : ℂ) 1, (∃ j k, I.complexChart ξ' = ξ + I.bubblingData.gluing.torusLattice j k) → ξ' ∈ T)
    (ξs : RealFourSpace) (y : Quot I.bubblingData.DeckRelated) (hys : Quot.mk I.bubblingData.DeckRelated (I.chartMap ξs) = y) :
    (ball (0 : RealFourSpace) 1 ∩ (Quot.mk I.bubblingData.DeckRelated ∘ I.chartMap) ⁻¹' {y}).encard ≤ ((⌊I.slope⌋₊ * (⌊I.centerHeight⌋₊ + 1) : ℕ) : ℕ∞) := by
  classical
  obtain ⟨T, hTm, hT⟩ := hm (I.complexChart (I.scale * (realFourSpaceToComplexPair ξs).2))
  set c : ℂ := (I.scale : ℂ) * I.centerHeight with hc
  set A : ℂ := chartFirstCoordNonlinear I (I.scale * (realFourSpaceToComplexPair ξs).2) + c * (realFourSpaceToComplexPair ξs).1 with hA
  have hc0 : c ≠ 0 := by
    rw [hc]; exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.ofReal_ne_zero.2 ha.ne')
  let t : ℂ → ℝ := fun η => ((chartFirstCoordNonlinear I η).im - A.im - I.scale * I.centerHeight) / (2 * π)
  let G : ℂ → ℤ → RealFourSpace := fun η m => complexPairToRealFourSpace ((A + (m : ℂ) * (2 * π * Complex.I) - chartFirstCoordNonlinear I η) / c, η / I.scale)
  let S : Finset RealFourSpace := T.biUnion fun η => (Finset.Icc ⌈t η⌉ (⌈t η⌉ + (⌊I.centerHeight⌋₊ : ℤ))).image (G η)
  have hsub : ball (0 : RealFourSpace) 1 ∩ (Quot.mk I.bubblingData.DeckRelated ∘ I.chartMap) ⁻¹' {y} ⊆ (S : Set RealFourSpace) := by
    rintro ξ ⟨hξ, hy⟩
    have hq : Quot.mk I.bubblingData.DeckRelated (I.chartMap ξs) = Quot.mk I.bubblingData.DeckRelated (I.chartMap ξ) := by
      rw [hys]; exact hy.symm
    obtain ⟨j, k, m, h⟩ := (deckRelated_iff _ _ _).1 (deckRelated_of_quot_mk_eq _ hq)
    rw [realFourSpaceToComplexPair_chartMap, realFourSpaceToComplexPair_chartMap, Prod.ext_iff] at h
    obtain ⟨h1, h2⟩ := h
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    have hξn : ‖ξ‖ < 1 := mem_ball_zero_iff.1 hξ
    have hη : (I.scale : ℂ) * (realFourSpaceToComplexPair ξ).2 ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      nlinarith [norm_realFourSpaceToComplexPair_snd_le ξ, norm_nonneg (realFourSpaceToComplexPair ξ).2]
    have hηT := hT _ hη ⟨j, k, h2⟩
    have hcim : (c * (realFourSpaceToComplexPair ξ).1).im = I.scale * I.centerHeight * ξ 1 := by rw [hc]; simp [realFourSpaceToComplexPair]
    have h2pi : ((m : ℂ) * (2 * π * Complex.I)).im = m * (2 * π) := by simp
    have hIm : (chartFirstCoordNonlinear I (I.scale * (realFourSpaceToComplexPair ξ).2)).im + I.scale * I.centerHeight * ξ 1 = A.im + m * (2 * π) := by
      have := congrArg Complex.im h1
      simp only [Complex.add_im] at this
      rw [hcim, h2pi] at this; exact this
    have hx1 : |ξ 1| < 1 := (abs_apply_one_le_norm ξ).trans_lt hξn
    have hc'0 : 0 < I.scale * I.centerHeight := mul_pos hr ha
    have hc'a : I.scale * I.centerHeight ≤ I.centerHeight := by nlinarith
    have hpi : 3 < π := Real.pi_gt_three
    have hx1' := abs_lt.1 hx1
    have hlo : t (I.scale * (realFourSpaceToComplexPair ξ).2) < m := by
      show ((chartFirstCoordNonlinear I (I.scale * (realFourSpaceToComplexPair ξ).2)).im - A.im - I.scale * I.centerHeight) / (2 * π) < m
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hhi : (m : ℝ) - t (I.scale * (realFourSpaceToComplexPair ξ).2) < I.centerHeight := by
      show (m : ℝ) - ((chartFirstCoordNonlinear I (I.scale * (realFourSpaceToComplexPair ξ).2)).im - A.im - I.scale * I.centerHeight) / (2 * π) < I.centerHeight
      have : (m : ℝ) * (2 * π) - ((chartFirstCoordNonlinear I (I.scale * (realFourSpaceToComplexPair ξ).2)).im - A.im - I.scale * I.centerHeight) < I.centerHeight * (2 * π) := by
        nlinarith
      have h2p : (0 : ℝ) < 2 * π := by positivity
      have h3 : (m : ℝ) - I.centerHeight < ((chartFirstCoordNonlinear I (I.scale * (realFourSpaceToComplexPair ξ).2)).im - A.im - I.scale * I.centerHeight) / (2 * π) := by
        rw [lt_div_iff₀ h2p]; nlinarith
      linarith
    have hcl : ⌈t (I.scale * (realFourSpaceToComplexPair ξ).2)⌉ ≤ m := Int.ceil_le.2 hlo.le
    have hch : m ≤ ⌈t (I.scale * (realFourSpaceToComplexPair ξ).2)⌉ + (⌊I.centerHeight⌋₊ : ℤ) := by
      rw [Int.natCast_floor_eq_floor ha.le]
      have : m - ⌈t (I.scale * (realFourSpaceToComplexPair ξ).2)⌉ ≤ ⌊I.centerHeight⌋ := by
        rw [Int.le_floor]; push_cast
        linarith [Int.le_ceil (t (I.scale * (realFourSpaceToComplexPair ξ).2))]
      linarith
    have hG : G (I.scale * (realFourSpaceToComplexPair ξ).2) m = ξ := by
      apply realFourSpaceToComplexPair_injective
      simp only [G, realFourSpaceToComplexPair_complexPairToRealFourSpace]
      refine Prod.ext ?_ ?_
      · show (A + (m : ℂ) * (2 * π * Complex.I) - chartFirstCoordNonlinear I (I.scale * (realFourSpaceToComplexPair ξ).2)) / c = (realFourSpaceToComplexPair ξ).1
        rw [div_eq_iff hc0]; linear_combination -h1
      · show (I.scale : ℂ) * (realFourSpaceToComplexPair ξ).2 / I.scale = (realFourSpaceToComplexPair ξ).2
        exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨_, hηT, Finset.mem_image.2 ⟨m, Finset.mem_Icc.2 ⟨hcl, hch⟩, hG⟩⟩)
  calc (ball (0 : RealFourSpace) 1 ∩ (Quot.mk I.bubblingData.DeckRelated ∘ I.chartMap) ⁻¹' {y}).encard ≤ (S : Set RealFourSpace).encard :=
        Set.encard_le_encard hsub
    _ = (S.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard S
    _ ≤ _ := by
      refine Nat.cast_le.2 ?_
      calc S.card ≤ ∑ η ∈ T, ((Finset.Icc ⌈t η⌉ (⌈t η⌉ + (⌊I.centerHeight⌋₊ : ℤ))).image (G η)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _η ∈ T, (⌊I.centerHeight⌋₊ + 1) := by
            refine Finset.sum_le_sum fun η _ => (Finset.card_image_le).trans ?_
            rw [Int.card_Icc]; omega
        _ = T.card * (⌊I.centerHeight⌋₊ + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_floor hTm)

theorem exists_multiplicityLe_chartMap (I : ScaledChart) (hr : 0 < I.scale) (hr1 : I.scale ≤ 1) (ha : 0 < I.centerHeight)
    (hm : ∀ ξ, ∃ T : Finset ℂ, (T.card : ℝ) ≤ I.slope ∧
      ∀ ξ' ∈ ball (0 : ℂ) 1, (∃ j k, I.complexChart ξ' = ξ + I.bubblingData.gluing.torusLattice j k) → ξ' ∈ T) :
    ∃ n : ℕ, MultiplicityLe (Quot.mk I.bubblingData.DeckRelated ∘ I.chartMap) (ball 0 1) n ∧ (n : ℝ) ≤ (1 + I.centerHeight) * I.slope := by
  obtain ⟨T0, hT0, -⟩ := hm 0
  have hm0 : 0 ≤ I.slope := le_trans (Nat.cast_nonneg _) hT0
  refine ⟨⌊I.slope⌋₊ * (⌊I.centerHeight⌋₊ + 1), ?_, ?_⟩
  · intro y
    by_cases hne : (ball (0 : RealFourSpace) 1 ∩ (Quot.mk I.bubblingData.DeckRelated ∘ I.chartMap) ⁻¹' {y}).Nonempty
    · obtain ⟨ξs, -, hys⟩ := hne
      exact encard_ball_inter_chartMap_fibre_le I hr hr1 ha hm ξs y hys
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]; simp
  · push_cast
    have h1 : (⌊I.slope⌋₊ : ℝ) ≤ I.slope := Nat.floor_le hm0
    have h2 : (⌊I.centerHeight⌋₊ : ℝ) ≤ I.centerHeight := Nat.floor_le ha.le
    nlinarith [Nat.cast_nonneg (α := ℝ) ⌊I.slope⌋₊]

end ChartMultiplicity
end MonopoleEquations.BubbleGluing
