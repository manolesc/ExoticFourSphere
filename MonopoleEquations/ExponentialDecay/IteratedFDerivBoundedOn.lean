import Mathlib
import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
open scoped ContDiff Topology
open Metric Set
noncomputable section
namespace MonopoleEquations.PotentialSpinorCoordinates
open PlanarFieldEquations

theorem norm_iteratedFDeriv_continuousLinearMap_le {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (L : X →L[ℝ] Y) (x : X) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i L x‖ ≤ ‖L‖ := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have : fderiv ℝ L = fun _ => L := by funext y; exact L.fderiv
  rw [this]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [iteratedFDeriv_const_of_ne hk.ne']; simp

variable {Z E A : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem norm_iteratedFDerivWithin_map_fst_le {U : Set ℂ} {Zf : ℂ → Z} {j : ℕ} {K : ℝ} (hU : IsOpen U) (hZ : ContDiffOn ℝ ∞ Zf U)
    (hK : IteratedFDerivBoundedOn j K Zf U) {p : ℂ × E} (hp : p.1 ∈ U) {i : ℕ} (hij : i ≤ j) (hi : 1 ≤ i) :
    ‖iteratedFDerivWithin ℝ i (fun p : ℂ × E => (Zf p.1, p.2)) (U ×ˢ univ) p‖ ≤ max K 1 := by
  have hS : IsOpen (U ×ˢ (univ : Set E)) := hU.prod isOpen_univ
  have hpS : p ∈ U ×ˢ (univ : Set E) := ⟨hp, trivial⟩
  have hpre : (ContinuousLinearMap.fst ℝ ℂ E) ⁻¹' U = U ×ˢ (univ : Set E) := by
    ext q; simp
  have h1 : ContDiffOn ℝ ∞ (fun p : ℂ × E => Zf p.1) (U ×ˢ univ) :=
    hZ.comp contDiffOn_fst (fun q hq => hq.1)
  have h2 : ContDiffOn ℝ ∞ (fun p : ℂ × E => p.2) (U ×ˢ univ) := contDiffOn_snd
  rw [iteratedFDerivWithin_prodMk (h1 p hpS) (h2 p hpS) hS.uniqueDiffOn hpS
    (by exact_mod_cast le_top), ContinuousMultilinearMap.opNorm_prod]
  refine max_le_max ?_ ?_
  · have e := (ContinuousLinearMap.fst ℝ ℂ E).iteratedFDerivWithin_comp_right (f := Zf) hZ
      hU.uniqueDiffOn (by rw [hpre]; exact hS.uniqueDiffOn) (x := p) hp (i := i)
      (by exact_mod_cast le_top)
    rw [hpre] at e
    have e2 : (Zf ∘ (ContinuousLinearMap.fst ℝ ℂ E)) = fun p : ℂ × E => Zf p.1 := rfl
    rw [e2] at e
    rw [e]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hf : ∏ _i : Fin i, ‖(ContinuousLinearMap.fst ℝ ℂ E)‖ ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => ContinuousLinearMap.norm_fst_le _ _ _)
    have hz : ‖iteratedFDerivWithin ℝ i Zf U p.1‖ ≤ K := by
      rw [iteratedFDerivWithin_of_isOpen i hU hp]; exact hK i hij p.1 hp
    calc _ ≤ K * 1 := mul_le_mul hz hf (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          ((norm_nonneg _).trans hz)
      _ = K := mul_one K
  · rw [iteratedFDerivWithin_of_isOpen i hS hpS]
    have : (fun p : ℂ × E => p.2) = ⇑(ContinuousLinearMap.snd ℝ ℂ E) := rfl
    rw [this]
    exact (norm_iteratedFDeriv_continuousLinearMap_le _ _ hi).trans (ContinuousLinearMap.norm_snd_le _ _ _)

theorem exists_iteratedFDerivBoundedOn_comp [FiniteDimensional ℝ Z] [FiniteDimensional ℝ E] (Φ : Z × E → A)
    (hΦ : ContDiff ℝ ∞ Φ) (j : ℕ) (K M : ℝ) : ∃ C, ∀ (U : Set ℂ) (Zf : ℂ → Z), IsOpen U →
    ContDiffOn ℝ ∞ Zf U → IteratedFDerivBoundedOn j K Zf U →
    IteratedFDerivBoundedOn j C (fun p : ℂ × E => Φ (Zf p.1, p.2)) (U ×ˢ closedBall 0 M) ∧
    ContDiffOn ℝ ∞ (fun p : ℂ × E => Φ (Zf p.1, p.2)) (U ×ˢ univ) := by
  have hc : IsCompact (closedBall (0 : Z) K ×ˢ closedBall (0 : E) M) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hb : ∀ i : ℕ, ∃ B, ∀ x ∈ closedBall (0 : Z) K ×ˢ closedBall (0 : E) M,
      ‖iteratedFDeriv ℝ i Φ x‖ ≤ B := fun i =>
    hc.exists_bound_of_continuousOn
      ((hΦ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn)
  choose B hB using hb
  set Cφ := ∑ i ∈ Finset.range (j + 1), |B i| with hCφ
  set D := max K 1 with hD
  have hD1 : 1 ≤ D := le_max_right _ _
  have hCφ0 : 0 ≤ Cφ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(Nat.factorial j : ℝ) * Cφ * D ^ j, fun U Zf hU hZ hK => ?_⟩
  have hS : IsOpen (U ×ˢ (univ : Set E)) := hU.prod isOpen_univ
  have hΨ : ContDiffOn ℝ ∞ (fun p : ℂ × E => (Zf p.1, p.2)) (U ×ˢ univ) :=
    (hZ.comp contDiffOn_fst (fun q hq => hq.1)).prodMk contDiffOn_snd
  have hG : ContDiffOn ℝ ∞ (fun p : ℂ × E => Φ (Zf p.1, p.2)) (U ×ˢ univ) :=
    hΦ.comp_contDiffOn hΨ
  refine ⟨fun i hi p hp => ?_, hG⟩
  have hpS : p ∈ U ×ˢ (univ : Set E) := ⟨hp.1, trivial⟩
  rw [← iteratedFDerivWithin_of_isOpen i hS hpS]
  have hmem : (Zf p.1, p.2) ∈ closedBall (0 : Z) K ×ˢ closedBall (0 : E) M := by
    refine ⟨?_, hp.2⟩
    have := hK 0 (Nat.zero_le _) p.1 hp.1
    rw [norm_iteratedFDeriv_zero] at this
    simpa using this
  have key := norm_iteratedFDerivWithin_comp_le (g := Φ) (f := fun p : ℂ × E => (Zf p.1, p.2))
    (n := i) (s := U ×ˢ univ) (t := univ) (x := p) (N := ∞) hΦ.contDiffOn hΨ
    (by exact_mod_cast le_top) uniqueDiffOn_univ hS.uniqueDiffOn (mapsTo_univ _ _) hpS
    (C := Cφ) (D := D) (fun i' hi' => by
      rw [iteratedFDerivWithin_univ]
      refine (hB i' _ hmem).trans ((le_abs_self _).trans ?_)
      exact Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega)))
    (fun i' h1 h2 => (norm_iteratedFDerivWithin_map_fst_le hU hZ hK (p := p) hp.1 (by omega) h1).trans
      (le_self_pow₀ hD1 (by omega)))
  refine key.trans ?_
  have f1 : (Nat.factorial i : ℝ) ≤ Nat.factorial j := by exact_mod_cast Nat.factorial_le hi
  have f2 : D ^ i ≤ D ^ j := pow_le_pow_right₀ hD1 hi
  have : (0 : ℝ) ≤ D ^ i := by positivity
  calc (Nat.factorial i : ℝ) * Cφ * D ^ i ≤ (Nat.factorial j : ℝ) * Cφ * D ^ j := by gcongr

theorem iteratedFDerivBoundedOn_prodMk {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {U : Set ℂ} {f : ℂ → X} {g : ℂ → Y} {j : ℕ} {K₁ K₂ : ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (h1 : IteratedFDerivBoundedOn j K₁ f U) (h2 : IteratedFDerivBoundedOn j K₂ g U) :
    IteratedFDerivBoundedOn j (max K₁ K₂) (fun z => (f z, g z)) U := by
  intro i hi z hz
  rw [iteratedFDeriv_prodMk (hf.contDiffAt (hU.mem_nhds hz)) (hg.contDiffAt (hU.mem_nhds hz))
    (by exact_mod_cast le_top), ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (h1 i hi z hz) (h2 i hi z hz)

theorem iteratedFDerivBoundedOn_continuousLinearMap_comp {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {U : Set ℂ} {f : ℂ → X} {j : ℕ} {K : ℝ} (hU : IsOpen U) (L : X →L[ℝ] Y)
    (hf : ContDiffOn ℝ ∞ f U) (h : IteratedFDerivBoundedOn j K f U) : IteratedFDerivBoundedOn j (‖L‖ * K) (fun z => L (f z)) U := by
  intro i hi z hz
  have := L.norm_iteratedFDeriv_comp_left (f := f) (x := z) (N := ∞) (n := i)
    (hf.contDiffAt (hU.mem_nhds hz)) (by exact_mod_cast le_top)
  exact this.trans (mul_le_mul_of_nonneg_left (h i hi z hz) (norm_nonneg _))

theorem iteratedFDerivBoundedOn_mono {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {S S' : Set X} {f : X → Y} {j : ℕ} {K K' : ℝ} (h : IteratedFDerivBoundedOn j K f S) (hS : S' ⊆ S)
    (hK : K ≤ K') : IteratedFDerivBoundedOn j K' f S' := fun i hi z hz => (h i hi z (hS hz)).trans hK

end MonopoleEquations.PotentialSpinorCoordinates
