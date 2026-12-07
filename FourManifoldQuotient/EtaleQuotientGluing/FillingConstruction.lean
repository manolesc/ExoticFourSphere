import FourManifoldQuotient.EtaleQuotientGluing.ClosedManifoldQuotientOfFamily
import FourManifoldQuotient.EtaleQuotientGluing.FillingGluingMap
import Mathlib.Analysis.Complex.Polynomial.Basic

open scoped Manifold ContDiff Topology
open Set Metric Filter

namespace FourManifoldQuotient.FillingConstruction

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (c : TubularInvolution X)
  (A : Matrix (Fin 2) (Fin 2) ℤ)

noncomputable def complexSqrt (u : ℂ) : ℂ := (IsAlgClosed.exists_pow_nat_eq u two_pos).choose
theorem complexSqrt_sq (u : ℂ) : complexSqrt u ^ 2 = u := (IsAlgClosed.exists_pow_nat_eq u two_pos).choose_spec

def freeOrbitLabel (x : X) : Set X ⊕ CircleProdCircle := .inl {x, c.involution x}

open Classical in
noncomputable def fillingPointLabel (p : CircleProdCircle × ℂ) : Set X ⊕ CircleProdCircle :=
  if p.2 = 0 then .inr p.1 else freeOrbitLabel c (c.tube ((fillingGluingMap A p).1, complexSqrt (fillingGluingMap A p).2))

def nonFixedPoints : Set X := {x | c.involution x ≠ x}
def torusTimesUnitDisc : Set (CircleProdCircle × ℂ) := univ ×ˢ ball 0 1

theorem mem_torusTimesUnitDisc {p : CircleProdCircle × ℂ} : p ∈ torusTimesUnitDisc ↔ ‖p.2‖ < 1 := by simp [torusTimesUnitDisc]
theorem isOpen_torusTimesUnitDisc : IsOpen torusTimesUnitDisc := isOpen_univ.prod isOpen_ball

variable {c A}

theorem freeOrbitLabel_involution (x : X) : freeOrbitLabel c (c.involution x) = freeOrbitLabel c x := by
  simp only [freeOrbitLabel, c.involution_involution, pair_comm]

theorem freeOrbitLabel_eq_iff {x y : X} : freeOrbitLabel c x = freeOrbitLabel c y ↔ y = x ∨ y = c.involution x := by
  constructor
  · intro h
    have h1 : ({x, c.involution x} : Set X) = {y, c.involution y} := Sum.inl.inj h
    have : y ∈ ({x, c.involution x} : Set X) := by rw [h1]; exact Or.inl rfl
    exact this
  · rintro (rfl | rfl)
    · rfl
    · exact (freeOrbitLabel_involution x).symm

theorem norm_sq_eq_norm_of_fillingGluingMap_eq {p : CircleProdCircle × ℂ} {t : CircleProdCircle} {z : ℂ} (h : fillingGluingMap A p = (t, z ^ 2)) :
    ‖z‖ ^ 2 = ‖p.2‖ := by
  rw [← norm_fillingGluingMap_snd A p, h, norm_pow]

theorem norm_lt_of_fillingGluingMap_eq {p : CircleProdCircle × ℂ} {t : CircleProdCircle} {z : ℂ} (h : fillingGluingMap A p = (t, z ^ 2)) {r : ℝ} (hr : 0 ≤ r)
    (h1 : ‖p.2‖ < r ^ 2) : ‖z‖ < r :=
  lt_of_pow_lt_pow_left₀ 2 hr (by rwa [norm_sq_eq_norm_of_fillingGluingMap_eq h])

theorem norm_lt_one_of_fillingGluingMap_eq {p : CircleProdCircle × ℂ} {t : CircleProdCircle} {z : ℂ} (h : fillingGluingMap A p = (t, z ^ 2))
    (h1 : ‖p.2‖ < 1) : ‖z‖ < 1 := norm_lt_of_fillingGluingMap_eq h zero_le_one (by simpa using h1)

theorem ne_zero_of_fillingGluingMap_eq_sq {p : CircleProdCircle × ℂ} {t : CircleProdCircle} {z : ℂ} (h : fillingGluingMap A p = (t, z ^ 2))
    (h0 : p.2 ≠ 0) : z ≠ 0 := by
  rintro rfl
  exact fillingGluingMap_snd_ne_zero A h0 (by simp [h])

theorem exists_fillingGluingMap_eq_sq (A : Matrix (Fin 2) (Fin 2) ℤ) (p : CircleProdCircle × ℂ) :
    ∃ t z, fillingGluingMap A p = (t, z ^ 2) := ⟨_, complexSqrt (fillingGluingMap A p).2, by rw [complexSqrt_sq]⟩

theorem fillingPointLabel_eq_freeOrbitLabel_tube {p : CircleProdCircle × ℂ} {t : CircleProdCircle} {z : ℂ} (h : fillingGluingMap A p = (t, z ^ 2)) (h0 : p.2 ≠ 0)
    (h1 : ‖p.2‖ < 1) : fillingPointLabel c A p = freeOrbitLabel c (c.tube (t, z)) := by
  rw [fillingPointLabel, if_neg h0, h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (complexSqrt_sq (z ^ 2)) with e | e
  · rw [e]
  · rw [e, ← c.involution_tube_eq_tube_neg t z (norm_lt_one_of_fillingGluingMap_eq h h1), freeOrbitLabel_involution]

theorem fillingPointLabel_mk_zero (t : CircleProdCircle) : fillingPointLabel c A (t, 0) = .inr t := by simp [fillingPointLabel]

theorem tube_inj_of_norm_lt_one {t t' : CircleProdCircle} {z z' : ℂ} (h : ‖z‖ < 1) (h' : ‖z'‖ < 1)
    (e : c.tube (t, z) = c.tube (t', z')) : t = t' ∧ z = z' :=
  Prod.mk.inj (c.tube_injOn (mem_torusTimesUnitDisc.2 h) (mem_torusTimesUnitDisc.2 h') e)

theorem tube_mem_nonFixedPoints {t : CircleProdCircle} {z : ℂ} (h0 : z ≠ 0) (h : ‖z‖ < 1) : c.tube (t, z) ∈ nonFixedPoints c := by
  intro e
  obtain ⟨t', e'⟩ := (c.involution_eq_self_iff _).1 e
  exact h0 (tube_inj_of_norm_lt_one (by simp) h e').2.symm

theorem sq_eq_of_freeOrbitLabel_tube_eq {t t' : CircleProdCircle} {z z' : ℂ} (h : ‖z‖ < 1) (h' : ‖z'‖ < 1)
    (e : freeOrbitLabel c (c.tube (t, z)) = freeOrbitLabel c (c.tube (t', z'))) : (t, z ^ 2) = (t', z' ^ 2) := by
  rcases freeOrbitLabel_eq_iff.1 e with e | e
  · obtain ⟨rfl, rfl⟩ := tube_inj_of_norm_lt_one h' h e; rfl
  · rw [c.involution_tube_eq_tube_neg t z h] at e
    obtain ⟨rfl, rfl⟩ := tube_inj_of_norm_lt_one h' (by simpa using h) e; simp

theorem injOn_fillingPointLabel {B : Matrix (Fin 2) (Fin 2) ℤ} (hB : B * A = 1) : InjOn (fillingPointLabel c A) torusTimesUnitDisc := by
  rintro ⟨t, v⟩ hp ⟨t', v'⟩ hq e
  obtain ⟨s, z, h⟩ := exists_fillingGluingMap_eq_sq A (t, v)
  obtain ⟨s', z', h'⟩ := exists_fillingGluingMap_eq_sq A (t', v')
  rw [mem_torusTimesUnitDisc] at hp hq
  by_cases h0 : v = 0 <;> by_cases h0' : v' = 0
  · subst h0 h0'
    rw [fillingPointLabel_mk_zero, fillingPointLabel_mk_zero] at e
    rw [Sum.inr.inj e]
  · subst h0
    rw [fillingPointLabel_mk_zero, fillingPointLabel_eq_freeOrbitLabel_tube h' h0' hq] at e
    cases e
  · subst h0'
    rw [fillingPointLabel_mk_zero, fillingPointLabel_eq_freeOrbitLabel_tube h h0 hp] at e
    cases e
  · rw [fillingPointLabel_eq_freeOrbitLabel_tube h h0 hp, fillingPointLabel_eq_freeOrbitLabel_tube h' h0' hq] at e
    have e2 := congrArg (fillingGluingMap B) (h.trans ((sq_eq_of_freeOrbitLabel_tube_eq (norm_lt_one_of_fillingGluingMap_eq h hp) (norm_lt_one_of_fillingGluingMap_eq h' hq) e).trans h'.symm))
    rwa [fillingGluingMap_fillingGluingMap _ _ h0, fillingGluingMap_fillingGluingMap _ _ h0', hB, fillingGluingMap_one, fillingGluingMap_one] at e2

theorem isLocalDiffeomorphAt_involution (x : X) : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ c.involution x :=
  isLocalDiffeomorphAt_of_invOn (g := c.involution) isOpen_univ isOpen_univ (mapsTo_univ _ _) (mapsTo_univ _ _)
    (fun x _ => c.involution_involution x) (fun x _ => c.involution_involution x) c.contMDiff_involution.contMDiffOn c.contMDiff_involution.contMDiffOn
    (mem_univ x)

theorem isLocallyDiffeomorphicCoincidence_freeOrbitLabel : IsLocallyDiffeomorphicCoincidence (𝓡 4) (𝓡 4) (nonFixedPoints c) (nonFixedPoints c) (freeOrbitLabel c) (freeOrbitLabel c) := by
  intro x _ y _ e
  rcases freeOrbitLabel_eq_iff.1 e with rfl | rfl
  · exact ⟨id, isLocalDiffeomorphAt_id _, rfl, Eventually.of_forall fun _ => rfl⟩
  · exact ⟨c.involution, isLocalDiffeomorphAt_involution _, rfl, Eventually.of_forall freeOrbitLabel_involution⟩

theorem eventually_freeOrbitLabel_ne [T2Space X] (x y : X) (e : freeOrbitLabel c x ≠ freeOrbitLabel c y) :
    ∀ᶠ p in 𝓝 (x, y), freeOrbitLabel c p.1 ≠ freeOrbitLabel c p.2 := by
  have h : IsOpen {p : X × X | p.2 ≠ p.1 ∧ p.2 ≠ c.involution p.1} :=
    (isOpen_ne_fun continuous_snd continuous_fst).inter
      (isOpen_ne_fun continuous_snd (c.contMDiff_involution.continuous.comp continuous_fst))
  filter_upwards [h.mem_nhds (not_or.1 (mt freeOrbitLabel_eq_iff.2 e))] with p hp
  exact mt freeOrbitLabel_eq_iff.1 (not_or.2 hp)

theorem locallyInjectiveOn_freeOrbitLabel [T2Space X] : LocallyInjectiveOn (nonFixedPoints c) (freeOrbitLabel c) := by
  intro x hx
  obtain ⟨W', W, hW', hW, h1, h2, hd⟩ := t2_separation hx
  refine ⟨W ∩ c.involution ⁻¹' W', inter_mem (hW.mem_nhds h2)
    (c.contMDiff_involution.continuous.continuousAt (hW'.mem_nhds h1)), fun a ha b hb e => ?_⟩
  rcases freeOrbitLabel_eq_iff.1 e with rfl | rfl
  · rfl
  · exact absurd hb.1 (disjoint_left.1 hd ha.2)

theorem exists_localDiffeomorph_freeOrbitLabel_comp_eq [Fact LocalDiffeomorphCriteria] {B : Matrix (Fin 2) (Fin 2) ℤ} (hB : B * A = 1) (hB' : A * B = 1)
    {p : CircleProdCircle × ℂ} {t : CircleProdCircle} {z : ℂ} (h : fillingGluingMap A p = (t, z ^ 2)) (h0 : p.2 ≠ 0) (h1 : ‖p.2‖ < 1) :
    ∃ φ : CircleProdCircle × ℂ → X, IsLocalDiffeomorphAt modelWithCornersTorusComplex (𝓡 4) ∞ φ p ∧ φ p = c.tube (t, z) ∧
      ∀ᶠ p' in 𝓝 p, freeOrbitLabel c (φ p') = fillingPointLabel c A p' := by
  obtain ⟨k, hk, k0, k1, -⟩ := exists_localInverse_of_isLocalDiffeomorphAt (isLocalDiffeomorphAt_id_prod_sq (p := (t, z)) (ne_zero_of_fillingGluingMap_eq_sq h h0))
  have hf := isLocalDiffeomorphAt_fillingGluingMap hB hB' h0
  have h2 := isLocalDiffeomorphAt_comp hk hf h
  have h3 : (k ∘ fillingGluingMap A) p = (t, z) := by rw [Function.comp, h]; exact k0
  refine ⟨c.tube ∘ k ∘ fillingGluingMap A, isLocalDiffeomorphAt_comp (c.tube_isLocalDiffeomorphAt t z (norm_lt_one_of_fillingGluingMap_eq h h1)) h2 h3, congrArg c.tube h3, ?_⟩
  have a1 : ∀ᶠ p' in 𝓝 p, ((k (fillingGluingMap A p')).1, (k (fillingGluingMap A p')).2 ^ 2) = fillingGluingMap A p' :=
    (continuousAt_of_isLocalDiffeomorphAt hf).eventually (p := fun y => ((k y).1, (k y).2 ^ 2) = y) (by rw [h]; exact k1)
  filter_upwards [a1, isOpen_snd_ne_zero.mem_nhds h0, isOpen_torusTimesUnitDisc.mem_nhds (mem_torusTimesUnitDisc.2 h1)] with q q1 q2 q3
  exact (fillingPointLabel_eq_freeOrbitLabel_tube q1.symm q2 (mem_torusTimesUnitDisc.1 q3)).symm

theorem isLocallyDiffeomorphicCoincidence_fillingPointLabel [Fact LocalDiffeomorphCriteria] {B : Matrix (Fin 2) (Fin 2) ℤ} (hB : B * A = 1) (hB' : A * B = 1) :
    IsLocallyDiffeomorphicCoincidence modelWithCornersTorusComplex (𝓡 4) torusTimesUnitDisc (nonFixedPoints c) (fillingPointLabel c A) (freeOrbitLabel c) := by
  rintro ⟨s, v⟩ hp y _ e
  by_cases h0 : v = 0
  · subst h0; rw [fillingPointLabel_mk_zero] at e; cases e
  obtain ⟨t, z, h⟩ := exists_fillingGluingMap_eq_sq A (s, v)
  rw [mem_torusTimesUnitDisc] at hp
  rw [fillingPointLabel_eq_freeOrbitLabel_tube h h0 hp] at e
  rcases freeOrbitLabel_eq_iff.1 e with rfl | rfl
  · exact exists_localDiffeomorph_freeOrbitLabel_comp_eq hB hB' h h0 hp
  · rw [c.involution_tube_eq_tube_neg t z (norm_lt_one_of_fillingGluingMap_eq h hp)]
    exact exists_localDiffeomorph_freeOrbitLabel_comp_eq hB hB' (by simpa using h) h0 hp

theorem isCompact_image_tube_closedBall {r : ℝ} (hr : r < 1) : IsCompact (c.tube '' (univ ×ˢ closedBall 0 r)) := by
  refine (isCompact_univ.prod (isCompact_closedBall 0 r)).image_of_continuousOn ?_
  rintro ⟨t, z⟩ hp
  exact (continuousAt_of_isLocalDiffeomorphAt (c.tube_isLocalDiffeomorphAt t z (lt_of_le_of_lt (by simpa using hp) hr))).continuousWithinAt

theorem isOpen_image_tube_ball {r : ℝ} (hr : r < 1) : IsOpen (c.tube '' (univ ×ˢ ball 0 r)) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨t, z⟩, hp, rfl⟩
  exact image_mem_nhds_of_isLocalDiffeomorphAt (c.tube_isLocalDiffeomorphAt t z (lt_trans (by simpa using hp) hr))
    ((isOpen_univ.prod isOpen_ball).mem_nhds hp)

theorem exists_radius_not_mem_image_tube_closedBall {x : X} (hx : x ∈ nonFixedPoints c) :
    ∃ r, 0 < r ∧ r < 1 ∧ x ∉ c.tube '' (univ ×ˢ closedBall 0 r) := by
  by_cases h : x ∈ c.tube '' (univ ×ˢ closedBall 0 (1 / 2))
  · obtain ⟨⟨t, z⟩, hp, rfl⟩ := h
    have hz : ‖z‖ ≤ 1 / 2 := by simpa using hp
    have h0 : 0 < ‖z‖ := norm_pos_iff.2 (by rintro rfl; exact hx ((c.involution_eq_self_iff _).2 ⟨t, rfl⟩))
    refine ⟨‖z‖ / 2, by linarith, by linarith, ?_⟩
    rintro ⟨⟨t', z'⟩, hp', e⟩
    have hz' : ‖z'‖ ≤ ‖z‖ / 2 := by simpa using hp'
    obtain ⟨-, rfl⟩ := tube_inj_of_norm_lt_one (by linarith) (by linarith) e
    linarith
  · exact ⟨1 / 2, by norm_num, by norm_num, h⟩

theorem isClosedCoincidence_fillingPointLabel_freeOrbitLabel [T2Space X] [Fact LocalDiffeomorphCriteria] {B : Matrix (Fin 2) (Fin 2) ℤ} (hB : B * A = 1)
    (hB' : A * B = 1) : IsClosedCoincidence torusTimesUnitDisc (nonFixedPoints c) (fillingPointLabel c A) (freeOrbitLabel c) := by
  rintro ⟨s, v⟩ hp y hy e
  rw [mem_torusTimesUnitDisc] at hp
  by_cases h0 : v = 0
  · subst h0
    obtain ⟨r, r0, r1, hr⟩ := exists_radius_not_mem_image_tube_closedBall hy
    have o1 : IsOpen {p : CircleProdCircle × ℂ | ‖p.2‖ < r ^ 2} := isOpen_lt (by fun_prop) continuous_const
    have := (o1.prod (isCompact_image_tube_closedBall (c := c) r1).isClosed.isOpen_compl).mem_nhds
      (x := ((s, 0), y)) ⟨by simpa using pow_pos r0 2, hr⟩
    filter_upwards [this] with ⟨⟨s', v'⟩, y'⟩ ⟨q1, q2⟩ e'
    by_cases h0 : v' = 0
    · subst h0; rw [fillingPointLabel_mk_zero] at e'; cases e'
    obtain ⟨t, z, h⟩ := exists_fillingGluingMap_eq_sq A (s', v')
    have hz := norm_lt_of_fillingGluingMap_eq h r0.le q1
    have q3 : ‖v'‖ < 1 := lt_trans q1 (by nlinarith)
    rw [fillingPointLabel_eq_freeOrbitLabel_tube h h0 q3] at e'
    rcases freeOrbitLabel_eq_iff.1 e' with e | e
    · exact q2 ⟨(t, z), by simpa using hz.le, e.symm⟩
    · rw [c.involution_tube_eq_tube_neg t z (hz.trans r1)] at e
      exact q2 ⟨(t, -z), by simpa using hz.le, e.symm⟩
  · obtain ⟨t, z, h⟩ := exists_fillingGluingMap_eq_sq A (s, v)
    obtain ⟨φ, h1, h2, h3⟩ := exists_localDiffeomorph_freeOrbitLabel_comp_eq (c := c) hB hB' h h0 hp
    rw [fillingPointLabel_eq_freeOrbitLabel_tube h h0 hp, ← h2] at e
    have a1 := ((continuousAt_of_isLocalDiffeomorphAt h1).prodMap' (continuousAt_id (x := y))).eventually (eventually_freeOrbitLabel_ne _ _ e)
    have a2 := (continuousAt_fst (p := ((s, v), y))).eventually h3
    filter_upwards [a1, a2] with q q1 q2
    rw [← q2]; exact q1

theorem exists_freeOrbitLabel_eq_compl_tube_or_fillingPointLabel {B : Matrix (Fin 2) (Fin 2) ℤ} (hB' : A * B = 1) (x : X) (hx : x ∈ nonFixedPoints c) :
    (∃ y ∈ (c.tube '' (univ ×ˢ ball 0 (1 / 2)))ᶜ, freeOrbitLabel c x = freeOrbitLabel c y) ∨
      ∃ y ∈ (univ : Set CircleProdCircle) ×ˢ closedBall (0 : ℂ) (1 / 2), freeOrbitLabel c x = fillingPointLabel c A y := by
  by_cases h : x ∈ c.tube '' (univ ×ˢ ball 0 (1 / 2))
  · obtain ⟨⟨t, z⟩, hp, rfl⟩ := h
    have hz : ‖z‖ < 1 / 2 := by simpa using hp
    have h0 : z ≠ 0 := by rintro rfl; exact hx ((c.involution_eq_self_iff _).2 ⟨t, rfl⟩)
    have h1 : (t, z ^ 2).2 ≠ 0 := pow_ne_zero 2 h0
    have h2 : ‖(fillingGluingMap B (t, z ^ 2)).2‖ ≤ 1 / 2 := by
      rw [norm_fillingGluingMap_snd, norm_pow]; nlinarith [norm_nonneg z]
    refine Or.inr ⟨fillingGluingMap B (t, z ^ 2), ⟨trivial, mem_closedBall_zero_iff.2 h2⟩, ?_⟩
    exact (fillingPointLabel_eq_freeOrbitLabel_tube (by rw [fillingGluingMap_fillingGluingMap _ _ h1, hB', fillingGluingMap_one]) (fillingGluingMap_snd_ne_zero B h1) (by linarith)).symm
  · exact Or.inl ⟨x, h, rfl⟩

end FourManifoldQuotient.FillingConstruction

namespace FourManifoldQuotient
open FillingConstruction

theorem quotientFillingExists_of_criteria [Fact ExistsClosedManifoldQuotient] [Fact LocalDiffeomorphCriteria] : QuotientFillingExists := by
  intro X _ _ _ c A hA
  obtain ⟨B, hB, hB'⟩ := exists_mul_eq_one_of_det_eq_one_or_neg_one hA
  have inj := injOn_fillingPointLabel (c := c) hB
  obtain ⟨Y, t, ch, cl, sc, j, h1, h2, h3, h4⟩ := exists_closedFourManifold_quotient_of_union (I₁ := 𝓡 4) (I₂ := modelWithCornersTorusComplex)
    (ContinuousLinearEquiv.ofFinrankEq (by simp)) (ContinuousLinearEquiv.ofFinrankEq (by simp))
    (B₂ := univ ×ˢ closedBall 0 1) (freeOrbitLabel c) (fillingPointLabel c A)
    (isOpen_ne_fun c.contMDiff_involution.continuous continuous_id) isOpen_torusTimesUnitDisc isCompact_univ
    (isCompact_univ.prod (isCompact_closedBall 0 1)) (subset_univ _)
    (prod_mono subset_rfl ball_subset_closedBall)
    (isOpen_image_tube_ball (c := c) (r := 1 / 2) (by norm_num)).isClosed_compl.isCompact
    (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) (1 / 2)))
    (fun x hx e => by
      obtain ⟨t, rfl⟩ := (c.involution_eq_self_iff x).1 e
      exact hx ⟨(t, 0), by simp, rfl⟩)
    (prod_mono subset_rfl (closedBall_subset_ball (by norm_num))) ⟨(1, 0), by simp [mem_torusTimesUnitDisc]⟩
    isLocallyDiffeomorphicCoincidence_freeOrbitLabel (isLocallyDiffeomorphicCoincidence_fillingPointLabel hB hB')
    (fun x hx y hy e => ⟨id, isLocalDiffeomorphAt_id _, inj hx hy e, Eventually.of_forall fun _ => rfl⟩)
    (fun x _ y _ e => eventually_freeOrbitLabel_ne x y e) (isClosedCoincidence_fillingPointLabel_freeOrbitLabel hB hB')
    (fun x hx y hy e => by
      have : IsOpen {p : (CircleProdCircle × ℂ) × CircleProdCircle × ℂ | p.1 ≠ p.2} :=
        isOpen_ne_fun continuous_fst continuous_snd
      filter_upwards [this.mem_nhds (x := (x, y)) (fun h => e (congrArg _ h)),
        (isOpen_torusTimesUnitDisc.prod isOpen_torusTimesUnitDisc).mem_nhds (x := (x, y)) ⟨hx, hy⟩] with p p1 p2 e'
      exact p1 (inj p2.1 p2.2 e'))
    locallyInjectiveOn_freeOrbitLabel (fun x hx => ⟨torusTimesUnitDisc, isOpen_torusTimesUnitDisc.mem_nhds hx, inj⟩) (exists_freeOrbitLabel_eq_compl_tube_or_fillingPointLabel hB')
    (by
      rintro ⟨s, v⟩ hp
      by_cases h0 : v = 0
      · subst h0; exact Or.inr ⟨(s, 0), by simp, rfl⟩
      obtain ⟨t, z, h⟩ := exists_fillingGluingMap_eq_sq A (s, v)
      rw [mem_torusTimesUnitDisc] at hp
      rw [fillingPointLabel_eq_freeOrbitLabel_tube h h0 hp]
      exact exists_freeOrbitLabel_eq_compl_tube_or_fillingPointLabel hB' _ (tube_mem_nonFixedPoints (ne_zero_of_fillingGluingMap_eq_sq h h0) (norm_lt_one_of_fillingGluingMap_eq h hp)))
  refine ⟨Y, t, ch, cl, sc, ⟨⟨j ∘ freeOrbitLabel c, j ∘ fillingPointLabel c A, h1, fun x y hx hy => ?_, ?_,
    fun t v hv => h2 _ (mem_torusTimesUnitDisc.2 hv), fun x t hx e => ?_, fun y => ?_, ?_⟩⟩⟩
  · rw [← freeOrbitLabel_eq_iff]
    exact ⟨h3 (Or.inl ⟨x, hx, rfl⟩) (Or.inl ⟨y, hy, rfl⟩), congrArg j⟩
  · exact fun p hp q hq e => inj hp hq (h3 (Or.inr ⟨p, hp, rfl⟩) (Or.inr ⟨q, hq, rfl⟩) e)
  · have := h3 (Or.inl ⟨x, hx, rfl⟩) (Or.inr ⟨(t, 0), by simp [mem_torusTimesUnitDisc], rfl⟩) e
    rw [fillingPointLabel_mk_zero] at this; cases this
  · rcases h4 y with h | ⟨⟨s, v⟩, hp, rfl⟩
    · exact Or.inl h
    by_cases h0 : v = 0
    · subst h0; exact Or.inr ⟨s, rfl⟩
    obtain ⟨t, z, h⟩ := exists_fillingGluingMap_eq_sq A (s, v)
    rw [mem_torusTimesUnitDisc] at hp
    exact Or.inl ⟨_, tube_mem_nonFixedPoints (ne_zero_of_fillingGluingMap_eq_sq h h0) (norm_lt_one_of_fillingGluingMap_eq h hp), congrArg j (fillingPointLabel_eq_freeOrbitLabel_tube h h0 hp).symm⟩
  · exact fun t v t' z h0 h1 h => congrArg j (fillingPointLabel_eq_freeOrbitLabel_tube h h0 h1)

instance instFactQuotientFillingExists [Fact ExistsClosedManifoldQuotient] [Fact LocalDiffeomorphCriteria] :
    Fact QuotientFillingExists := ⟨quotientFillingExists_of_criteria⟩

end FourManifoldQuotient
