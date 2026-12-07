import MonopoleEquations.RadialAndCylinderGauges.IteratedFDerivGraphBounds
open scoped ContDiff Topology
open Filter Metric
open scoped Nat
noncomputable section
namespace MonopoleEquations
namespace GraphCompositionDerivBounds
variable {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma norm_iteratedFDeriv_succ_comp_graph_le_mul {G : ℂ × E → A} {f : ℂ → E} {U : Set ℂ} {z : ℂ} (hU : IsOpen U) (hz : z ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hG : ContDiffOn ℝ ∞ G (U ×ˢ Set.univ)) (j : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hG' : ∀ i ≤ j + 1, ‖iteratedFDeriv ℝ i G (z, f z)‖ ≤ K)
    (hf' : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f z‖ ≤ K) :
    ‖iteratedFDeriv ℝ (j + 1) (fun x => G (x, f x)) z‖ ≤
      (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (i ! * K * (1 + K) ^ i) * (1 + K)) *
        (1 + ‖iteratedFDeriv ℝ (j + 1) f z‖) := by
  have ht : IsOpen (U ×ˢ (Set.univ : Set E)) := hU.prod isOpen_univ
  set X := ‖iteratedFDeriv ℝ (j + 1) f z‖ with hX
  have hX0 : 0 ≤ X := norm_nonneg _
  have hh : ContDiffOn ℝ ∞ (fun x => (x, f x)) U := contDiffOn_id.prodMk hf
  have hu : ContDiffOn ℝ ∞ (fun x => fderiv ℝ G (x, f x)) U :=
    (hG.fderiv_of_isOpen ht infty_add_one_le_infty).comp hh (fun x hx => ⟨hx, trivial⟩)
  have hv : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (fun y => (y, f y)) x) U :=
    hh.fderiv_of_isOpen hU infty_add_one_le_infty
  have hder : fderiv ℝ (fun x => G (x, f x)) =ᶠ[𝓝 z] fun x =>
      ContinuousLinearMap.compL ℝ ℂ (ℂ × E) A (fderiv ℝ G (x, f x))
        (fderiv ℝ (fun y => (y, f y)) x) := by
    filter_upwards [hU.mem_nhds hz] with x hx
    have hGd : DifferentiableAt ℝ G (x, f x) :=
      (hG.contDiffAt (ht.mem_nhds ⟨hx, trivial⟩)).differentiableAt (by simp)
    have hhd : DifferentiableAt ℝ (fun y => (y, f y)) x :=
      (hh.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    rw [ContinuousLinearMap.compL_apply]
    exact fderiv_comp (g := G) (f := fun y => (y, f y)) x hGd hhd
  rw [← norm_iteratedFDeriv_fderiv, (hder.iteratedFDeriv ℝ j).eq_of_nhds,
    ← iteratedFDerivWithin_of_isOpen j hU hz]
  refine (ContinuousLinearMap.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one _ hu hv
    hU.uniqueDiffOn hz (natCast_le_infty j) (ContinuousLinearMap.norm_compL_le ℝ ℂ (ℂ × E) A)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hij : i ≤ j := by rw [Finset.mem_range] at hi; omega
  rw [iteratedFDerivWithin_of_isOpen i hU hz, iteratedFDerivWithin_of_isOpen (j - i) hU hz]
  have b1 : ‖iteratedFDeriv ℝ i (fun x => fderiv ℝ G (x, f x)) z‖ ≤ i ! * K * (1 + K) ^ i := by
    refine norm_iteratedFDeriv_comp_graph_le hU hz hf (hG.fderiv_of_isOpen ht infty_add_one_le_infty) i K hK (fun k hk => ?_)
      (fun k _ hk => hf' k (by omega))
    rw [norm_iteratedFDeriv_fderiv]; exact hG' (k + 1) (by omega)
  have b2 : ‖iteratedFDeriv ℝ (j - i) (fun x => fderiv ℝ (fun y => (y, f y)) x) z‖ ≤
      (1 + K) * (1 + X) := by
    rw [norm_iteratedFDeriv_fderiv]
    refine (norm_iteratedFDeriv_graph_le (hf.contDiffAt (hU.mem_nhds hz)) (j - i + 1) (by omega)).trans ?_
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; simp only [Nat.sub_zero]; rw [← hX]; nlinarith
    · have := hf' (j - i + 1) (by omega); nlinarith
  have hc : (0 : ℝ) ≤ j.choose i := Nat.cast_nonneg _
  have hb1 : (0 : ℝ) ≤ i ! * K * (1 + K) ^ i := by positivity
  calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x => fderiv ℝ G (x, f x)) z‖ *
        ‖iteratedFDeriv ℝ (j - i) (fun x => fderiv ℝ (fun y => (y, f y)) x) z‖
      ≤ (j.choose i : ℝ) * (i ! * K * (1 + K) ^ i) * ((1 + K) * (1 + X)) := by
        gcongr
    _ = _ := by ring

end GraphCompositionDerivBounds
open PlanarFieldEquations GraphCompositionDerivBounds

theorem compositionDerivBounds_holds : CompositionDerivBounds := by
  intro j K
  refine ⟨(∑ i ∈ Finset.range (j + 1), (i ! * K * (1 + K) ^ i)) +
    ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (i ! * K * (1 + K) ^ i) * (1 + K), ?_⟩
  intro E _ _ _ A _ _ G f U z hU hz hf hG hGK hfK
  have hG' : ∀ i ≤ j + 1, ‖iteratedFDeriv ℝ i G (z, f z)‖ ≤ K :=
    fun i hi => hGK i hi (z, f z) (Set.mem_singleton _)
  have hf' : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f z‖ ≤ K := fun i hi => hfK i hi z (Set.mem_singleton _)
  have hK : 0 ≤ K := (norm_nonneg _).trans (hG' 0 (by omega))
  have hS1 : 0 ≤ ∑ i ∈ Finset.range (j + 1), ((i ! : ℝ) * K * (1 + K) ^ i) :=
    Finset.sum_nonneg fun i _ => by positivity
  have hS2 : 0 ≤ ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * (i ! * K * (1 + K) ^ i) * (1 + K) :=
    Finset.sum_nonneg fun i _ => by positivity
  refine ⟨fun i hi x hx => ?_, ?_⟩
  · rw [Set.mem_singleton_iff] at hx; subst hx
    refine (norm_iteratedFDeriv_comp_graph_le hU hz hf hG i K hK (fun k hk => hG' k (by omega))
      (fun k _ hk => hf' k (by omega))).trans ?_
    refine le_trans ?_ (le_add_of_nonneg_right hS2)
    exact Finset.single_le_sum (f := fun i => (i ! : ℝ) * K * (1 + K) ^ i)
      (fun i _ => by positivity) (Finset.mem_range.2 (by omega))
  · have hX0 : 0 ≤ ‖iteratedFDeriv ℝ (j + 1) f z‖ := norm_nonneg _
    refine (norm_iteratedFDeriv_succ_comp_graph_le_mul hU hz hf hG j K hK hG' hf').trans ?_
    gcongr
    exact le_add_of_nonneg_left hS1

instance instFactCompositionDerivBounds : Fact CompositionDerivBounds := ⟨compositionDerivBounds_holds⟩

end MonopoleEquations
