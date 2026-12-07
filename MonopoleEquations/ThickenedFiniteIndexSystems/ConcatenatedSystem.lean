import MonopoleEquations.ThickenedFiniteIndexSystems.DegreeProperties
import MonopoleEquations.ThickenedFiniteIndexSystems.ConcatenationTimeReparam
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations.SystemConcatenation
open MonopoleEquations ParametrizedGaugeSystem

variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup L'] [NormedSpace ℝ L']
  [Group G]

def concatSystem (𝒢 𝒢₂ : ParametrizedGaugeSystem X Y L L' G) (O : Set X) : ParametrizedGaugeSystem X Y L L' G where
  action s := if s ≤ 1/2 then 𝒢.action (timeReparamOntoReal s) else 𝒢₂.action (timeReparamLateRise s)
  configurationAction := 𝒢.configurationAction
  equationAction := 𝒢.equationAction
  gaugeFixingAction := 𝒢.gaugeFixingAction
  expMap := 𝒢.expMap
  fieldEquation s := if s ≤ 1/2 then 𝒢.fieldEquation (timeReparamOntoReal s) else 𝒢₂.fieldEquation (timeReparamLateRise s)
  gaugeFixing s := if s ≤ 1/2 then 𝒢.gaugeFixing (timeReparamOntoReal s) else 𝒢₂.gaugeFixing (timeReparamLateRise s)
  domain := {z | z.1 < 1/2 ∧ (timeReparamOntoReal z.1, z.2) ∈ 𝒢.domain} ∪ {z | 1/2 < z.1 ∧ (timeReparamLateRise z.1, z.2) ∈ 𝒢₂.domain} ∪
    Ioo (1/4 : ℝ) (3/4) ×ˢ O

def concatOrientation {E : Type} (R R₂ : ℝ → E) (s : ℝ) : E := if s ≤ 1/2 then R (timeReparamOntoReal s) else R₂ (timeReparamLateRise s)

def AgreeNearJunction (𝒢 𝒢₂ : ParametrizedGaugeSystem X Y L L' G) (O : Set X) : Prop :=
  IsOpen O ∧ (∀ x g, x ∈ O → 𝒢.action 1 g x ∈ O) ∧
    (∀ x ∈ O, (1, x) ∈ 𝒢.domain ∧ (0, x) ∈ 𝒢₂.domain ∧ 𝒢.fieldEquation 1 x = 𝒢₂.fieldEquation 0 x ∧ 𝒢.gaugeFixing 1 x = 𝒢₂.gaugeFixing 0 x) ∧
    (∀ x, (1, x) ∈ 𝒢.zeroSet → x ∈ O) ∧ ∀ x, (0, x) ∈ 𝒢₂.zeroSet → x ∈ O

def earlyRegion (O : Set X) : Set (ℝ × X) := {z | z.1 < 1/2} ∪ Ioo (1/4 : ℝ) (3/4) ×ˢ O
def lateRegion (O : Set X) : Set (ℝ × X) := {z | 1/2 < z.1} ∪ Ioo (1/4 : ℝ) (3/4) ×ˢ O

variable {𝒢 𝒢₂ : ParametrizedGaugeSystem X Y L L' G} {O : Set X} {R R₂ : ℝ → X →L[ℝ] (Y × L') × RealCoordinateSpace 0}

theorem isOpen_earlyRegion (hO : IsOpen O) : IsOpen (earlyRegion O) :=
  (isOpen_lt continuous_fst continuous_const).union (isOpen_Ioo.prod hO)
theorem isOpen_lateRegion (hO : IsOpen O) : IsOpen (lateRegion O) :=
  (isOpen_lt continuous_const continuous_fst).union (isOpen_Ioo.prod hO)

theorem concatSystem_action_of_le_half {s : ℝ} (h : s ≤ 1/2) : (concatSystem 𝒢 𝒢₂ O).action s = 𝒢.action (timeReparamOntoReal s) := if_pos h
theorem concatSystem_action_of_half_lt {s : ℝ} (h : 1/2 < s) : (concatSystem 𝒢 𝒢₂ O).action s = 𝒢₂.action (timeReparamLateRise s) := if_neg (not_le.2 h)
theorem concatSystem_fieldEquation_of_le_half {s : ℝ} (h : s ≤ 1/2) : (concatSystem 𝒢 𝒢₂ O).fieldEquation s = 𝒢.fieldEquation (timeReparamOntoReal s) := if_pos h
theorem concatSystem_fieldEquation_of_half_lt {s : ℝ} (h : 1/2 < s) : (concatSystem 𝒢 𝒢₂ O).fieldEquation s = 𝒢₂.fieldEquation (timeReparamLateRise s) := if_neg (not_le.2 h)
theorem concatSystem_gaugeFixing_of_le_half {s : ℝ} (h : s ≤ 1/2) : (concatSystem 𝒢 𝒢₂ O).gaugeFixing s = 𝒢.gaugeFixing (timeReparamOntoReal s) := if_pos h
theorem concatSystem_gaugeFixing_of_half_lt {s : ℝ} (h : 1/2 < s) : (concatSystem 𝒢 𝒢₂ O).gaugeFixing s = 𝒢₂.gaugeFixing (timeReparamLateRise s) := if_neg (not_le.2 h)
theorem concatOrientation_of_le_half {E : Type} {R R₂ : ℝ → E} {s : ℝ} (h : s ≤ 1/2) : concatOrientation R R₂ s = R (timeReparamOntoReal s) := if_pos h
theorem concatOrientation_of_half_lt {E : Type} {R R₂ : ℝ → E} {s : ℝ} (h : 1/2 < s) : concatOrientation R R₂ s = R₂ (timeReparamLateRise s) :=
  if_neg (not_le.2 h)

theorem concatSystem_action_of_lt_three_quarters (hM : 𝒢.HasSameGermAlongZeros R 1 𝒢₂ R₂ 0) {s : ℝ} (h : s < 3/4) :
    (concatSystem 𝒢 𝒢₂ O).action s = 𝒢.action (timeReparamOntoReal s) := by
  by_cases h' : s ≤ 1/2
  · exact concatSystem_action_of_le_half h'
  · rw [concatSystem_action_of_half_lt (not_le.1 h'), timeReparamLateRise_eq_zero_of_le h.le, timeReparamOntoReal_eq_one (by linarith [not_le.1 h']), ← hM.action_eq]

theorem concatSystem_action_of_quarter_lt (hM : 𝒢.HasSameGermAlongZeros R 1 𝒢₂ R₂ 0) {s : ℝ} (h : 1/4 < s) :
    (concatSystem 𝒢 𝒢₂ O).action s = 𝒢₂.action (timeReparamLateRise s) := by
  by_cases h' : s ≤ 1/2
  · rw [concatSystem_action_of_le_half h', timeReparamLateRise_eq_zero_of_le (by linarith), timeReparamOntoReal_eq_one h.le, hM.action_eq]
  · exact concatSystem_action_of_half_lt (not_le.1 h')

theorem concatOrientation_of_lt_three_quarters (hM : 𝒢.HasSameGermAlongZeros R 1 𝒢₂ R₂ 0) {s : ℝ} (h : s < 3/4) : concatOrientation R R₂ s = R (timeReparamOntoReal s) := by
  by_cases h' : s ≤ 1/2
  · exact concatOrientation_of_le_half h'
  · rw [concatOrientation_of_half_lt (not_le.1 h'), timeReparamLateRise_eq_zero_of_le h.le, timeReparamOntoReal_eq_one (by linarith [not_le.1 h']), ← hM.orientation_eq]

theorem concatOrientation_of_quarter_lt (hM : 𝒢.HasSameGermAlongZeros R 1 𝒢₂ R₂ 0) {s : ℝ} (h : 1/4 < s) : concatOrientation R R₂ s = R₂ (timeReparamLateRise s) := by
  by_cases h' : s ≤ 1/2
  · rw [concatOrientation_of_le_half h', timeReparamLateRise_eq_zero_of_le (by linarith), timeReparamOntoReal_eq_one h.le, hM.orientation_eq]
  · exact concatOrientation_of_half_lt (not_le.1 h')

theorem concatSystem_infinitesimalAction_of_le_half {t : ℝ} (x : X) (h : t ≤ 1/2) : (concatSystem 𝒢 𝒢₂ O).infinitesimalAction t x = 𝒢.infinitesimalAction (timeReparamOntoReal t) x := by
  unfold ParametrizedGaugeSystem.infinitesimalAction; rw [concatSystem_action_of_le_half h]; rfl

theorem concatSystem_infinitesimalAction_of_half_lt (hM : 𝒢.HasSameGermAlongZeros R 1 𝒢₂ R₂ 0) {t : ℝ} (x : X) (h : 1/2 < t) :
    (concatSystem 𝒢 𝒢₂ O).infinitesimalAction t x = 𝒢₂.infinitesimalAction (timeReparamLateRise t) x := by
  unfold ParametrizedGaugeSystem.infinitesimalAction; rw [concatSystem_action_of_half_lt h]; rw [show (concatSystem 𝒢 𝒢₂ O).expMap = 𝒢₂.expMap from hM.expMap_eq]

theorem concatSystem_deformationOperator_of_le_half {t : ℝ} (x : X) (h : t ≤ 1/2) : (concatSystem 𝒢 𝒢₂ O).deformationOperator t x = 𝒢.deformationOperator (timeReparamOntoReal t) x := by
  unfold ParametrizedGaugeSystem.deformationOperator ParametrizedGaugeSystem.linearizedEquation; rw [concatSystem_fieldEquation_of_le_half h, concatSystem_gaugeFixing_of_le_half h]

theorem concatSystem_deformationOperator_of_half_lt {t : ℝ} (x : X) (h : 1/2 < t) : (concatSystem 𝒢 𝒢₂ O).deformationOperator t x = 𝒢₂.deformationOperator (timeReparamLateRise t) x := by
  unfold ParametrizedGaugeSystem.deformationOperator ParametrizedGaugeSystem.linearizedEquation; rw [concatSystem_fieldEquation_of_half_lt h, concatSystem_gaugeFixing_of_half_lt h]

theorem mem_concatSystem_domain_iff {z : ℝ × X} : z ∈ (concatSystem 𝒢 𝒢₂ O).domain ↔ (z.1 < 1/2 ∧ (timeReparamOntoReal z.1, z.2) ∈ 𝒢.domain) ∨
    (1/2 < z.1 ∧ (timeReparamLateRise z.1, z.2) ∈ 𝒢₂.domain) ∨ (z.1 ∈ Ioo (1/4 : ℝ) (3/4) ∧ z.2 ∈ O) := by
  simp only [concatSystem, Set.mem_union, Set.mem_ofPred_eq, Set.mem_prod, or_assoc]

theorem mem_domain_of_mem_concatSystem_domain_of_le_half (hO : AgreeNearJunction 𝒢 𝒢₂ O) {z : ℝ × X} (hz : z ∈ (concatSystem 𝒢 𝒢₂ O).domain) (h : z.1 ≤ 1/2) :
    (timeReparamOntoReal z.1, z.2) ∈ 𝒢.domain := by
  rcases mem_concatSystem_domain_iff.1 hz with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h2
  · linarith
  · rw [timeReparamOntoReal_eq_one h1.1.le]; exact (hO.2.2.1 _ h2).1

theorem mem_domain_of_mem_concatSystem_domain_of_half_lt (hO : AgreeNearJunction 𝒢 𝒢₂ O) {z : ℝ × X} (hz : z ∈ (concatSystem 𝒢 𝒢₂ O).domain) (h : 1/2 < z.1) :
    (timeReparamLateRise z.1, z.2) ∈ 𝒢₂.domain := by
  rcases mem_concatSystem_domain_iff.1 hz with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩
  · linarith
  · exact h2
  · rw [timeReparamLateRise_eq_zero_of_le h1.2.le]; exact (hO.2.2.1 _ h2).2.1

theorem mem_earlyRegion_of_mem_concatSystem_domain {z : ℝ × X} (hz : z ∈ (concatSystem 𝒢 𝒢₂ O).domain) (h : z.1 ≤ 1/2) : z ∈ earlyRegion O := by
  rcases mem_concatSystem_domain_iff.1 hz with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact absurd h (not_le.2 h1)
  · exact Or.inr ⟨h1, h2⟩

theorem mem_lateRegion_of_half_lt {z : ℝ × X} (h : 1/2 < z.1) : z ∈ lateRegion O := Or.inl h

theorem concatSystem_fieldEquation_gaugeFixing_of_mem_earlyRegion (hO : AgreeNearJunction 𝒢 𝒢₂ O) {z : ℝ × X} (hz : z ∈ earlyRegion O) :
    (concatSystem 𝒢 𝒢₂ O).fieldEquation z.1 z.2 = 𝒢.fieldEquation (timeReparamOntoReal z.1) z.2 ∧ (concatSystem 𝒢 𝒢₂ O).gaugeFixing z.1 z.2 = 𝒢.gaugeFixing (timeReparamOntoReal z.1) z.2 := by
  by_cases h : z.1 ≤ 1/2
  · rw [concatSystem_fieldEquation_of_le_half h, concatSystem_gaugeFixing_of_le_half h]; exact ⟨rfl, rfl⟩
  · rcases hz with hz | ⟨hz1, hz2⟩
    · exact absurd (le_of_lt (show z.1 < 1/2 from hz)) h
    · rw [concatSystem_fieldEquation_of_half_lt (not_le.1 h), concatSystem_gaugeFixing_of_half_lt (not_le.1 h), timeReparamLateRise_eq_zero_of_le hz1.2.le, timeReparamOntoReal_eq_one hz1.1.le]
      exact ⟨(hO.2.2.1 _ hz2).2.2.1.symm, (hO.2.2.1 _ hz2).2.2.2.symm⟩

theorem concatSystem_fieldEquation_gaugeFixing_of_mem_lateRegion (hO : AgreeNearJunction 𝒢 𝒢₂ O) {z : ℝ × X} (hz : z ∈ lateRegion O) :
    (concatSystem 𝒢 𝒢₂ O).fieldEquation z.1 z.2 = 𝒢₂.fieldEquation (timeReparamLateRise z.1) z.2 ∧
      (concatSystem 𝒢 𝒢₂ O).gaugeFixing z.1 z.2 = 𝒢₂.gaugeFixing (timeReparamLateRise z.1) z.2 := by
  by_cases h : z.1 ≤ 1/2
  · rcases hz with hz | ⟨hz1, hz2⟩
    · exact absurd h (not_le.2 hz)
    · rw [concatSystem_fieldEquation_of_le_half h, concatSystem_gaugeFixing_of_le_half h, timeReparamLateRise_eq_zero_of_le (by linarith [hz1.2]), timeReparamOntoReal_eq_one hz1.1.le]
      exact ⟨(hO.2.2.1 _ hz2).2.2.1, (hO.2.2.1 _ hz2).2.2.2⟩
  · rw [concatSystem_fieldEquation_of_half_lt (not_le.1 h), concatSystem_gaugeFixing_of_half_lt (not_le.1 h)]; exact ⟨rfl, rfl⟩

theorem concatSystem_actsTrivially_iff (hM : 𝒢.HasSameGermAlongZeros R 1 𝒢₂ R₂ 0) (g : G) : (concatSystem 𝒢 𝒢₂ O).ActsTrivially g ↔ 𝒢.ActsTrivially g := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun t x => ?_, h2, h3⟩
    obtain ⟨s, hs, rfl⟩ := exists_le_half_timeReparamOntoReal_eq t
    have := h1 s x
    rwa [concatSystem_action_of_le_half hs] at this
  · intro h
    refine ⟨fun t x => ?_, h.2.1, h.2.2⟩
    by_cases ht : t ≤ 1/2
    · rw [concatSystem_action_of_le_half ht]; exact h.1 _ _
    · rw [concatSystem_action_of_half_lt (not_le.1 ht)]; exact ((hM.actsTrivially_iff g).1 h).1 _ _

end MonopoleEquations.SystemConcatenation
