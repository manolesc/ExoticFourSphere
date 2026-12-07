import ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement.GradientSlabFlow

open scoped Manifold Topology ContDiff Bundle
open Set Function Filter

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement

open ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory ClassicalDifferentialTopology.ClassicalTopology.VectorFieldFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

namespace GradientSlabData

variable (S : GradientSlabData I M)

structure RegularInteriorLevel (b : ℝ) : Prop where
  level_mem_Ioo : b ∈ Ioo (S.lower + S.margin) (S.upper - S.margin)
  not_isCriticalPoint : ∀ z, S.heightFunction z = b → ¬ IsCriticalPoint I S.heightFunction z

def orbitsMeetingLevel (b : ℝ) : Set M := {x | ∃ t, S.heightFunction (S.cutoffFlow t x) = b}

def orbitsBelowLevel (b : ℝ) : Set M := {x | ∀ t, S.heightFunction (S.cutoffFlow t x) < b}

def orbitsAboveLevel (b : ℝ) : Set M := {x | ∀ t, b < S.heightFunction (S.cutoffFlow t x)}

variable {S} {b : ℝ}

lemma mem_orbitsMeetingLevel {x : M} : x ∈ S.orbitsMeetingLevel b ↔ ∃ t, S.heightFunction (S.cutoffFlow t x) = b := Iff.rfl
lemma mem_orbitsBelowLevel {x : M} : x ∈ S.orbitsBelowLevel b ↔ ∀ t, S.heightFunction (S.cutoffFlow t x) < b := Iff.rfl
lemma mem_orbitsAboveLevel {x : M} : x ∈ S.orbitsAboveLevel b ↔ ∀ t, b < S.heightFunction (S.cutoffFlow t x) := Iff.rfl

lemma heightFunction_lt_of_mem_orbitsBelowLevel {x : M} (hx : x ∈ S.orbitsBelowLevel b) : S.heightFunction x < b := by simpa using hx 0
lemma lt_heightFunction_of_mem_orbitsAboveLevel {x : M} (hx : x ∈ S.orbitsAboveLevel b) : b < S.heightFunction x := by simpa using hx 0

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
lemma RegularInteriorLevel.derivAlongCutoffField_pos (hb : S.RegularInteriorLevel b) {z : M} (hz : S.heightFunction z = b) : 0 < S.derivAlongCutoffField z :=
  S.derivAlongCutoffField_pos (hz ▸ hb.level_mem_Ioo) (hb.not_isCriticalPoint z hz)

lemma RegularInteriorLevel.time_eq_of_heightFunction_flow_eq (hb : S.RegularInteriorLevel b) {x : M} {t₁ t₂ : ℝ}
    (h₁ : S.heightFunction (S.cutoffFlow t₁ x) = b) (h₂ : S.heightFunction (S.cutoffFlow t₂ x) = b) : t₁ = t₂ := by
  by_contra hne
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact this h₂ h₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  set s := (t₁ + t₂) / 2 with hs
  have hconst : ∀ t ∈ Icc t₁ t₂, S.heightFunction (S.cutoffFlow t x) = b := fun t ht =>
    le_antisymm (h₂ ▸ S.monotone_heightFunction_flow x ht.2) (h₁ ▸ S.monotone_heightFunction_flow x ht.1)
  have hev : (fun t => S.heightFunction (S.cutoffFlow t x)) =ᶠ[𝓝 s] fun _ => b :=
    (eventuallyEq_of_mem (Icc_mem_nhds (by rw [hs]; linarith) (by rw [hs]; linarith)) hconst)
  have h0 : S.derivAlongCutoffField (S.cutoffFlow s x) = 0 :=
    (S.hasDerivAt_heightFunction_flow x s).unique (hev.hasDerivAt_iff.2 (hasDerivAt_const s b))
  have hsb : S.heightFunction (S.cutoffFlow s x) = b := hconst s ⟨by rw [hs]; linarith, by rw [hs]; linarith⟩
  exact (hb.derivAlongCutoffField_pos hsb).ne' h0

lemma RegularInteriorLevel.exists_heightFunction_flow_lt (hb : S.RegularInteriorLevel b) {x : M} {t₀ : ℝ} (h : S.heightFunction (S.cutoffFlow t₀ x) = b) :
    ∃ t, S.heightFunction (S.cutoffFlow t x) < b := by
  by_contra hne
  push Not at hne
  have : S.heightFunction (S.cutoffFlow (t₀ - 1) x) = b :=
    le_antisymm (h ▸ S.monotone_heightFunction_flow x (by linarith : t₀ - 1 ≤ t₀)) (hne _)
  have := hb.time_eq_of_heightFunction_flow_eq this h
  linarith

lemma RegularInteriorLevel.exists_lt_heightFunction_flow (hb : S.RegularInteriorLevel b) {x : M} {t₀ : ℝ} (h : S.heightFunction (S.cutoffFlow t₀ x) = b) :
    ∃ t, b < S.heightFunction (S.cutoffFlow t x) := by
  by_contra hne
  push Not at hne
  have : S.heightFunction (S.cutoffFlow (t₀ + 1) x) = b :=
    le_antisymm (hne _) (h ▸ S.monotone_heightFunction_flow x (by linarith : t₀ ≤ t₀ + 1))
  have := hb.time_eq_of_heightFunction_flow_eq h this
  linarith

lemma RegularInteriorLevel.orbitsMeetingLevel_eq (hb : S.RegularInteriorLevel b) :
    S.orbitsMeetingLevel b = {x | ∃ t, S.heightFunction (S.cutoffFlow t x) < b} ∩ {x | ∃ t, b < S.heightFunction (S.cutoffFlow t x)} := by
  ext x
  constructor
  · rintro ⟨t₀, h⟩; exact ⟨hb.exists_heightFunction_flow_lt h, hb.exists_lt_heightFunction_flow h⟩
  · rintro ⟨⟨t₁, h₁⟩, ⟨t₂, h₂⟩⟩
    have hmem : b ∈ uIcc (S.heightFunction (S.cutoffFlow t₁ x)) (S.heightFunction (S.cutoffFlow t₂ x)) := Icc_subset_uIcc ⟨h₁.le, h₂.le⟩
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (S.continuous_heightFunction_flow x).continuousOn hmem
    exact ⟨t, ht⟩

theorem RegularInteriorLevel.isOpen_orbitsMeetingLevel (hb : S.RegularInteriorLevel b) : IsOpen (S.orbitsMeetingLevel b) := by
  rw [hb.orbitsMeetingLevel_eq]
  refine IsOpen.inter ?_ ?_
  · have : {x : M | ∃ t, S.heightFunction (S.cutoffFlow t x) < b} = ⋃ t : ℝ, {x | S.heightFunction (S.cutoffFlow t x) < b} := by ext; simp
    rw [this]
    exact isOpen_iUnion fun t => isOpen_lt (S.contMDiff_heightFunction.continuous.comp (S.continuous_flow t))
      continuous_const
  · have : {x : M | ∃ t, b < S.heightFunction (S.cutoffFlow t x)} = ⋃ t : ℝ, {x | b < S.heightFunction (S.cutoffFlow t x)} := by ext; simp
    rw [this]
    exact isOpen_iUnion fun t => isOpen_lt continuous_const
      (S.contMDiff_heightFunction.continuous.comp (S.continuous_flow t))

theorem mem_orbitsMeetingLevel_or_below_or_above (x : M) : x ∈ S.orbitsMeetingLevel b ∨ x ∈ S.orbitsBelowLevel b ∨ x ∈ S.orbitsAboveLevel b := by
  by_cases h : x ∈ S.orbitsMeetingLevel b
  · exact Or.inl h
  right
  by_cases h₁ : ∃ t, S.heightFunction (S.cutoffFlow t x) < b
  · left
    intro t
    by_contra h₂
    rw [not_lt] at h₂
    obtain ⟨t₁, ht₁⟩ := h₁
    have hmem : b ∈ uIcc (S.heightFunction (S.cutoffFlow t₁ x)) (S.heightFunction (S.cutoffFlow t x)) := Icc_subset_uIcc ⟨ht₁.le, h₂⟩
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (S.continuous_heightFunction_flow x).continuousOn hmem
    exact h ⟨s, hs⟩
  · right
    push Not at h₁
    intro t
    exact lt_of_le_of_ne (h₁ t) fun e => h ⟨t, e.symm⟩

lemma not_mem_orbitsMeetingLevel_of_mem_orbitsBelowLevel {x : M} (hx : x ∈ S.orbitsBelowLevel b) : x ∉ S.orbitsMeetingLevel b :=
  fun ⟨t, ht⟩ => (hx t).ne ht

lemma not_mem_orbitsMeetingLevel_of_mem_orbitsAboveLevel {x : M} (hx : x ∈ S.orbitsAboveLevel b) : x ∉ S.orbitsMeetingLevel b :=
  fun ⟨t, ht⟩ => (hx t).ne' ht

lemma flow_mem_orbitsMeetingLevel_iff {x : M} (s : ℝ) : S.cutoffFlow s x ∈ S.orbitsMeetingLevel b ↔ x ∈ S.orbitsMeetingLevel b := by
  simp only [mem_orbitsMeetingLevel, ← S.cutoffFlow_add]
  constructor
  · rintro ⟨t, ht⟩; exact ⟨t + s, ht⟩
  · rintro ⟨t, ht⟩; exact ⟨t - s, by rwa [sub_add_cancel]⟩

lemma flow_mem_orbitsBelowLevel_iff {x : M} (s : ℝ) : S.cutoffFlow s x ∈ S.orbitsBelowLevel b ↔ x ∈ S.orbitsBelowLevel b := by
  simp only [mem_orbitsBelowLevel, ← S.cutoffFlow_add]
  constructor
  · intro h t; have := h (t - s); rwa [sub_add_cancel] at this
  · intro h t; exact h (t + s)

lemma flow_mem_orbitsAboveLevel_iff {x : M} (s : ℝ) : S.cutoffFlow s x ∈ S.orbitsAboveLevel b ↔ x ∈ S.orbitsAboveLevel b := by
  simp only [mem_orbitsAboveLevel, ← S.cutoffFlow_add]
  constructor
  · intro h t; have := h (t - s); rwa [sub_add_cancel] at this
  · intro h t; exact h (t + s)

def crossingTime (S : GradientSlabData I M) (b : ℝ) (x : M) : ℝ := by
  classical
  exact if h : ∃ t, S.heightFunction (S.cutoffFlow t x) = b then Classical.choose h else 0

def levelProjection (S : GradientSlabData I M) (b : ℝ) (x : M) : M := S.cutoffFlow (S.crossingTime b x) x

lemma crossingTime_eq_choose {x : M} (hx : x ∈ S.orbitsMeetingLevel b) : S.crossingTime b x = Classical.choose hx := by
  classical
  unfold crossingTime
  exact dif_pos hx

lemma heightFunction_flow_crossingTime {x : M} (hx : x ∈ S.orbitsMeetingLevel b) : S.heightFunction (S.cutoffFlow (S.crossingTime b x) x) = b := by
  rw [crossingTime_eq_choose hx]; exact Classical.choose_spec hx

lemma heightFunction_levelProjection {x : M} (hx : x ∈ S.orbitsMeetingLevel b) : S.heightFunction (S.levelProjection b x) = b := heightFunction_flow_crossingTime hx

lemma RegularInteriorLevel.crossingTime_eq_of_heightFunction_flow_eq (hb : S.RegularInteriorLevel b) {x : M} {t : ℝ} (h : S.heightFunction (S.cutoffFlow t x) = b) :
    S.crossingTime b x = t :=
  hb.time_eq_of_heightFunction_flow_eq (heightFunction_flow_crossingTime ⟨t, h⟩) h

lemma RegularInteriorLevel.crossingTime_flow (hb : S.RegularInteriorLevel b) {x : M} (hx : x ∈ S.orbitsMeetingLevel b) (s : ℝ) :
    S.crossingTime b (S.cutoffFlow s x) = S.crossingTime b x - s :=
  hb.crossingTime_eq_of_heightFunction_flow_eq (by rw [← S.cutoffFlow_add, sub_add_cancel]; exact heightFunction_flow_crossingTime hx)

lemma RegularInteriorLevel.levelProjection_flow (hb : S.RegularInteriorLevel b) {x : M} (hx : x ∈ S.orbitsMeetingLevel b) (s : ℝ) :
    S.levelProjection b (S.cutoffFlow s x) = S.levelProjection b x := by
  rw [levelProjection, hb.crossingTime_flow hx s, ← S.cutoffFlow_add, sub_add_cancel, levelProjection]

lemma levelProjection_mem_orbitsMeetingLevel {x : M} (hx : x ∈ S.orbitsMeetingLevel b) : S.levelProjection b x ∈ S.orbitsMeetingLevel b := by
  rw [levelProjection, flow_mem_orbitsMeetingLevel_iff]; exact hx

lemma RegularInteriorLevel.levelProjection_eq_self (hb : S.RegularInteriorLevel b) {z : M} (hz : S.heightFunction z = b) : S.levelProjection b z = z := by
  rw [levelProjection, hb.crossingTime_eq_of_heightFunction_flow_eq (t := 0) (by rwa [S.cutoffFlow_zero]), S.cutoffFlow_zero]

lemma flow_neg_crossingTime_levelProjection (x : M) : S.cutoffFlow (-S.crossingTime b x) (S.levelProjection b x) = x := S.flow_neg_flow _ _

end GradientSlabData

end ClassicalDifferentialTopology.ClassicalTopology.CriticalValueRearrangement
