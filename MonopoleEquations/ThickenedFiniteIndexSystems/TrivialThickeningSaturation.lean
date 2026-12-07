import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ThickeningZeroSetCompactness
open ParametrizedGaugeSystem

lemma exists_pos_le_one_forall_le {ι : Type} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) :
    ∃ ε > 0, ε ≤ 1 ∧ ∀ i ∈ s, ε ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ε, hε, h1, hs⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min ε (f a), lt_min hε (hf a (Finset.mem_insert_self a s)), (min_le_left _ _).trans h1, ?_⟩
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hs i hi)

lemma mk_mem_ball_zero_of_mem_ball_of_norm_lt {X : Type} [NormedAddCommGroup X] {N : ℕ} {p q : ℝ × X} {l : RealCoordinateSpace N} {δ : ℝ}
    (hp : p ∈ Metric.ball q δ) (hl : ‖l‖ < δ) :
    ((p.1, p.2, l) : ℝ × X × RealCoordinateSpace N) ∈ Metric.ball (q.1, q.2, (0 : RealCoordinateSpace N)) δ := by
  rw [Metric.mem_ball, Prod.dist_eq] at hp ⊢
  rw [Prod.dist_eq]
  simp only [dist_zero_right]
  have := max_lt_iff.1 hp
  exact max_lt_iff.2 ⟨this.1, max_lt_iff.2 ⟨this.2, hl⟩⟩

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G]

lemma continuous_prodMk_action (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hW : 𝒢.IsWeaklyAdmissible) (g : G) :
    Continuous fun z : ℝ × X => (z.1, 𝒢.action z.1 g z.2) := by
  have h : (fun z : ℝ × X => (z.1, 𝒢.action z.1 g z.2)) =
      fun z : ℝ × X => (z.1, 𝒢.action z.1 g 0 + 𝒢.configurationAction g z.2) := by
    funext z
    have := hW.action_sub_action z.1 g z.2 0
    rw [sub_zero] at this
    rw [sub_eq_iff_eq_add'.1 this]
  rw [h]
  exact continuous_fst.prodMk (((hW.contDiff_action_zero g).continuous.comp continuous_fst).add
    ((𝒢.configurationAction g).continuous.comp continuous_snd))

def saturation (𝒢 : ParametrizedGaugeSystem X Y L L' G) (U : Set (ℝ × X)) : Set (ℝ × X) := {z | ∃ g, (z.1, 𝒢.action z.1 g z.2) ∈ U}

lemma isOpen_saturation (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hW : 𝒢.IsWeaklyAdmissible) {U : Set (ℝ × X)} (hU : IsOpen U) :
    IsOpen (saturation 𝒢 U) := by
  have : saturation 𝒢 U = ⋃ g, (fun z : ℝ × X => (z.1, 𝒢.action z.1 g z.2)) ⁻¹' U := by
    ext z; simp [saturation]
  rw [this]
  exact isOpen_iUnion fun g => hU.preimage (continuous_prodMk_action 𝒢 hW g)

lemma action_mem_saturation (𝒢 : ParametrizedGaugeSystem X Y L L' G) (hW : 𝒢.IsWeaklyAdmissible) (U : Set (ℝ × X)) :
    ∀ t x h, (t, x) ∈ saturation 𝒢 U → (t, 𝒢.action t h x) ∈ saturation 𝒢 U := by
  rintro t x h ⟨g, hg⟩
  refine ⟨g * h⁻¹, ?_⟩
  show (t, 𝒢.action t (g * h⁻¹) (𝒢.action t h x)) ∈ U
  rw [← hW.action_mul, mul_assoc, inv_mul_cancel, mul_one]
  exact hg

lemma mem_trivialThickening_domain_iff (𝒢 : ParametrizedGaugeSystem X Y L L' G) {N : ℕ} (σ : Fin N → ℝ → X → Y) (O : Set (ℝ × X)) (ε : ℝ)
    (z : ℝ × X × RealCoordinateSpace N) : z ∈ (𝒢.trivialThickening σ O ε).domain ↔ (z.1, z.2.1) ∈ O ∧ ‖z.2.2‖ < ε := Iff.rfl

lemma trivialThickening_fieldEquation (𝒢 : ParametrizedGaugeSystem X Y L L' G) {N : ℕ} (σ : Fin N → ℝ → X → Y) (O : Set (ℝ × X)) (ε : ℝ)
    (t : ℝ) (x : X × RealCoordinateSpace N) : (𝒢.trivialThickening σ O ε).fieldEquation t x = 𝒢.fieldEquation t x.1 - ∑ i, x.2 i • σ i t x.1 := rfl

lemma trivialThickening_action (𝒢 : ParametrizedGaugeSystem X Y L L' G) {N : ℕ} (σ : Fin N → ℝ → X → Y) (O : Set (ℝ × X)) (ε : ℝ)
    (t : ℝ) (g : G) (x : X × RealCoordinateSpace N) : (𝒢.trivialThickening σ O ε).action t g x = (𝒢.action t g x.1, x.2) := rfl

lemma mem_trivialThickening_zeroSetOn_iff (𝒢 : ParametrizedGaugeSystem X Y L L' G) {N : ℕ} (σ : Fin N → ℝ → X → Y) (O : Set (ℝ × X)) (ε : ℝ)
    (S : Set ℝ) (z : ℝ × X × RealCoordinateSpace N) : z ∈ (𝒢.trivialThickening σ O ε).zeroSetOn S ↔
      ((z.1, z.2.1) ∈ O ∧ ‖z.2.2‖ < ε) ∧ (𝒢.trivialThickening σ O ε).fieldEquation z.1 z.2 = 0 ∧ z.1 ∈ S := by
  simp only [ParametrizedGaugeSystem.zeroSetOn, ParametrizedGaugeSystem.zeroSet, mem_ofPred_eq, mem_trivialThickening_domain_iff, and_assoc]

end ThickeningZeroSetCompactness
end MonopoleEquations
