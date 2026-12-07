import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
open scoped ContDiff Topology
open Filter Metric
open scoped Nat
noncomputable section
namespace MonopoleEquations
namespace GraphCompositionDerivBounds
variable {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma natCast_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

lemma infty_add_one_le_infty : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by simp

lemma norm_iteratedFDeriv_id_le_one (i : ℕ) (hi : 1 ≤ i) (z : ℂ) :
    ‖iteratedFDeriv ℝ i (fun x : ℂ => x) z‖ ≤ 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hid : (fderiv ℝ fun x : ℂ => x) = fun _ => ContinuousLinearMap.id ℝ ℂ :=
    funext fun _ => fderiv_id
  rw [← norm_iteratedFDeriv_fderiv, hid]
  rcases k with _ | k
  · simp only [norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_id_le
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp

lemma norm_iteratedFDeriv_graph_le {f : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) (i : ℕ) (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (fun x => (x, f x)) z‖ ≤ 1 + ‖iteratedFDeriv ℝ i f z‖ := by
  rw [iteratedFDeriv_prodMk (f := fun x : ℂ => x) (g := f) contDiffAt_id hf (natCast_le_infty i),
    ContinuousMultilinearMap.opNorm_prod]
  have h1 := norm_iteratedFDeriv_id_le_one i hi z
  have h2 := norm_nonneg (iteratedFDeriv ℝ i f z)
  exact max_le (by linarith) (by linarith)

lemma norm_iteratedFDeriv_comp_graph_le {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {g : ℂ × E → B} {f : ℂ → E}
    {U : Set ℂ} {z : ℂ} (hU : IsOpen U) (hz : z ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ Set.univ)) (n : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hg' : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (z, f z)‖ ≤ K)
    (hf' : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f z‖ ≤ K) :
    ‖iteratedFDeriv ℝ n (fun x => g (x, f x)) z‖ ≤ n ! * K * (1 + K) ^ n := by
  have ht : IsOpen (U ×ˢ (Set.univ : Set E)) := hU.prod isOpen_univ
  have hzt : (z, f z) ∈ U ×ˢ (Set.univ : Set E) := ⟨hz, trivial⟩
  have hfz : ContDiffAt ℝ ∞ f z := hf.contDiffAt (hU.mem_nhds hz)
  have key := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := g) (f := fun x => (x, f x))
    (s := U) (t := U ×ˢ Set.univ) (x := z) (N := ∞) hg (contDiffOn_id.prodMk hf) (natCast_le_infty n)
    ht.uniqueDiffOn hU.uniqueDiffOn (fun x hx => ⟨hx, trivial⟩) hz (C := K) (D := 1 + K) ?_ ?_
  · rw [iteratedFDerivWithin_of_isOpen n hU hz] at key; exact key
  · intro i hi; rw [iteratedFDerivWithin_of_isOpen i ht hzt]; exact hg' i hi
  · intro i h1 hi; rw [iteratedFDerivWithin_of_isOpen i hU hz]
    calc _ ≤ 1 + ‖iteratedFDeriv ℝ i f z‖ := norm_iteratedFDeriv_graph_le hfz i h1
      _ ≤ 1 + K := by linarith [hf' i h1 hi]
      _ ≤ (1 + K) ^ i := le_self_pow₀ (by linarith) (by omega)

end GraphCompositionDerivBounds
end MonopoleEquations
