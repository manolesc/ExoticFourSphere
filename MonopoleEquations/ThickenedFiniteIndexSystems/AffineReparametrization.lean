import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open ParametrizedGaugeSystem

namespace AffineReparametrization
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G] (𝒢 : ParametrizedGaugeSystem X Y L L' G)

lemma contDiff_add_mul_sub (a b : ℝ) : ContDiff ℝ ∞ fun s : ℝ => a + s * (b - a) := by fun_prop

lemma add_sub_div_mul_sub_cancel {a b : ℝ} (h : a ≠ b) (t : ℝ) : a + (t - a) / (b - a) * (b - a) = t := by
  have : b - a ≠ 0 := sub_ne_zero.2 h.symm
  rw [div_mul_cancel₀ _ this]; ring

lemma add_mul_sub_sub_div_cancel {a b : ℝ} (h : a ≠ b) (s : ℝ) : (a + s * (b - a) - a) / (b - a) = s := by
  have : b - a ≠ 0 := sub_ne_zero.2 h.symm
  rw [add_sub_cancel_left, mul_div_cancel_right₀ _ this]

lemma surjective_add_mul_sub {a b : ℝ} (h : a ≠ b) : Function.Surjective fun s : ℝ => a + s * (b - a) :=
  fun t => ⟨(t - a) / (b - a), add_sub_div_mul_sub_cancel h t⟩

lemma add_mul_sub_mem_Icc_iff {a b : ℝ} (h : a < b) (s : ℝ) : a + s * (b - a) ∈ Icc a b ↔ s ∈ Icc (0 : ℝ) 1 := by
  have hd : 0 < b - a := sub_pos.2 h
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra hs
      have : s * (b - a) < 0 := mul_neg_of_neg_of_pos (not_le.1 hs) hd
      linarith
    · by_contra hs
      have : (b - a) < s * (b - a) := by nlinarith [not_le.1 hs]
      linarith
  · rintro ⟨h1, h2⟩
    constructor
    · have := mul_nonneg h1 hd.le
      linarith
    · have : s * (b - a) ≤ 1 * (b - a) := mul_le_mul_of_nonneg_right h2 hd.le
      linarith

lemma add_mul_sub_mem_uIcc_iff {a b : ℝ} (h : a ≠ b) (s : ℝ) : a + s * (b - a) ∈ uIcc a b ↔ s ∈ Icc (0 : ℝ) 1 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [uIcc_of_lt h]; exact add_mul_sub_mem_Icc_iff h s
  · rw [uIcc_of_gt h]
    have e : a + s * (b - a) = b + (1 - s) * (a - b) := by ring
    rw [e, add_mul_sub_mem_Icc_iff h (1 - s)]
    simp only [mem_Icc, sub_nonneg, tsub_le_iff_right]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, by linarith⟩

lemma exists_isCompact_orbit_representatives_reparametrize {a b : ℝ} (h : a ≠ b)
    (hK : ∃ K : Set (ℝ × X), IsCompact K ∧ K ⊆ 𝒢.zeroSetOn (uIcc a b) ∧
      ∀ z ∈ 𝒢.zeroSetOn (uIcc a b), ∃ g, (z.1, 𝒢.action z.1 g z.2) ∈ K) :
    ∃ K : Set (ℝ × X), IsCompact K ∧
      K ⊆ (𝒢.reparametrize fun s => a + s * (b - a)).zeroSetOn (Icc 0 1) ∧
      ∀ z ∈ (𝒢.reparametrize fun s => a + s * (b - a)).zeroSetOn (Icc 0 1),
        ∃ g, (z.1, (𝒢.reparametrize fun s => a + s * (b - a)).action z.1 g z.2) ∈ K := by
  obtain ⟨K, hKc, hKs, hKg⟩ := hK
  refine ⟨(fun z : ℝ × X => ((z.1 - a) / (b - a), z.2)) '' K,
    hKc.image (by fun_prop), ?_, ?_⟩
  · rintro _ ⟨⟨t, x⟩, hz, rfl⟩
    have hz' := hKs hz
    have e := add_sub_div_mul_sub_cancel h t
    refine ⟨?_, (add_mul_sub_mem_uIcc_iff h _).1 (by simpa only [e] using hz'.2)⟩
    show (a + (t - a) / (b - a) * (b - a), x) ∈ 𝒢.domain ∧ 𝒢.fieldEquation (a + (t - a) / (b - a) * (b - a)) x = 0
    rw [e]; exact hz'.1
  · rintro ⟨s, x⟩ ⟨hz, hs⟩
    obtain ⟨g, hg⟩ := hKg (a + s * (b - a), x) ⟨hz, (add_mul_sub_mem_uIcc_iff h s).2 hs⟩
    refine ⟨g, _, hg, ?_⟩
    simp only [add_mul_sub_sub_div_cancel h s]
    rfl

end AffineReparametrization

open AffineReparametrization in
theorem affineReparametrizationCompact_of_operations [Fact OperationsPreserveAdmissibility] [Fact OrbitZeroSetCompactIffCompactLift] : AffineReparametrizationCompact := by
  intro X Y L L' G _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒢 R hR a b hab hc
  have hs := (Fact.out : OperationsPreserveAdmissibility) X Y L L' G 𝒢 hR.isAdmissible
  have hβ := hs.2.2.2.1 _ (contDiff_add_mul_sub a b)
  have hw' := ((Fact.out : OperationsPreserveAdmissibility) X Y L L' G _ hβ.1).1
  refine ⟨⟨hβ.1, hβ.2.1 hR.cutoffPerturbable, hβ.2.2.1 0 R hR.invariantOrientation⟩, ?_, fun s => ?_⟩
  · have h1 := ((Fact.out : OrbitZeroSetCompactIffCompactLift) X Y L L' G 𝒢 hs.1 _ isCompact_uIcc).1.1 hc
    exact ((Fact.out : OrbitZeroSetCompactIffCompactLift) X Y L L' G _ hw' _ isCompact_Icc).1.2 (exists_isCompact_orbit_representatives_reparametrize 𝒢 hab h1)
  · exact
      { action_eq := rfl
        configurationAction_eq := rfl
        equationAction_eq := rfl
        gaugeFixingAction_eq := rfl
        expMap_eq := rfl
        actsTrivially_iff := fun g => (hβ.2.2.2 (surjective_add_mul_sub hab) g).symm
        orientation_eq := rfl
        exists_isOpen_invariant_germ_eq := ⟨{x | (a + s * (b - a), x) ∈ 𝒢.domain},
          hR.isAdmissible.isOpen_domain.preimage (by fun_prop), fun x g hx => hR.isAdmissible.act_mem_domain _ x g hx,
          fun x hx => ⟨hx, hx, rfl, rfl⟩, fun x hx => hx.1, fun x hx => hx.1⟩ }

instance instFactAffineReparametrizationCompact [Fact OperationsPreserveAdmissibility] [Fact OrbitZeroSetCompactIffCompactLift] : Fact AffineReparametrizationCompact :=
  ⟨affineReparametrizationCompact_of_operations⟩

end MonopoleEquations
