import MonopoleEquations.SectionSpacesAndFibreAlgebras.HomotopySectionPreimage
import MonopoleEquations.LinearizationLimits.GaugeActionConvergence
import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientedExtensionRealization
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations.GaugeInvariantOpenDomain
open MonopoleEquations

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem exists_transition_mem_compactPiece (K : CompactShrinking 𝒜) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    ∃ b, x ∈ 𝒜.overlap a b ∧ 𝒜.transition a b x ∈ K.compactPiece b := by
  obtain ⟨b, hb, hK⟩ := K.exists_mem_interior ((𝒜.chart a).symm x)
  exact ⟨b, ⟨hx, hb⟩, interior_subset hK⟩

theorem norm_eq_norm_transition_of_isSection {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {u : 𝒜.LocalFamily W} (hu : κ.IsSection u) {a b : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.overlap a b) : ‖u a x‖ = ‖u b (𝒜.transition a b x)‖ := by
  rw [hu a b x hx, hκ.norm_apply_eq a b x hx]

theorem isSection_sub {κ : TransitionCocycle 𝒜 W} {u v : 𝒜.LocalFamily W} (hu : κ.IsSection u) (hv : κ.IsSection v) :
    κ.IsSection (fun a x => u a x - v a x) := fun a b x hx => by
  show u a x - v a x = κ a b x (u b (𝒜.transition a b x) - v b (𝒜.transition a b x))
  rw [hu a b x hx, hv a b x hx, map_sub]

theorem exists_norm_eq_on_compactPiece (K : CompactShrinking 𝒜) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {u : 𝒜.LocalFamily W} (hu : κ.IsSection u)
    {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) : ∃ b, ∃ y ∈ K.compactPiece b, ‖u a x‖ = ‖u b y‖ := by
  obtain ⟨b, hov, hK⟩ := exists_transition_mem_compactPiece K hx
  exact ⟨b, _, hK, norm_eq_norm_transition_of_isSection hκ hu hov⟩

theorem exists_norm_le_of_continuousOn_compactPiece (K : CompactShrinking 𝒜) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) {u : 𝒜.LocalFamily W} (hu : κ.IsSection u)
    (hc : ∀ b, ContinuousOn (u b) (K.compactPiece b)) : ∃ C, 0 ≤ C ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖u a x‖ ≤ C := by
  have h : ∀ b, ∃ C, ∀ y ∈ K.compactPiece b, ‖u b y‖ ≤ C := fun b => (K.isCompact b).exists_bound_of_continuousOn (hc b)
  choose C hC using h
  refine ⟨∑ b, |C b|, Finset.sum_nonneg fun b _ => abs_nonneg _, fun a x hx => ?_⟩
  obtain ⟨b, y, hy, he⟩ := exists_norm_eq_on_compactPiece K hκ hu hx
  rw [he]
  exact (hC b y hy).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun b => |C b|) (fun b _ => abs_nonneg _) (Finset.mem_univ b)))

theorem eventually_norm_lt_of_tendsto_ultrafilter (K : CompactShrinking 𝒜) (l : Ultrafilter ℕ) {W' : Type} [NormedAddCommGroup W']
    (F : ℕ → 𝒜.LocalFamily W') (G : 𝒜.LocalFamily W') (C : ℝ)
    (htr : ∀ n a, ∀ x ∈ 𝒜.chartTarget a, ∃ b, ∃ y ∈ K.compactPiece b, ‖F n a x‖ = ‖F n b y‖)
    (hlim : ∀ b, ∀ y ∈ K.compactPiece b, ∀ yn : ℕ → RealFourSpace, (∀ᶠ n in (l : Filter ℕ), yn n ∈ K.compactPiece b) →
      Tendsto yn l (𝓝 y) → Tendsto (fun n => F n b (yn n)) l (𝓝 (G b y)))
    (hG : ∀ b, ∀ y ∈ K.compactPiece b, ‖G b y‖ < C) :
    ∀ᶠ n in (l : Filter ℕ), ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖F n a x‖ < C := by
  by_contra hne
  rw [← Ultrafilter.eventually_not] at hne
  have h1 : ∀ᶠ n in (l : Filter ℕ), ∃ b, ∃ y ∈ K.compactPiece b, C ≤ ‖F n b y‖ := hne.mono fun n hn => by
    push_neg at hn
    obtain ⟨a, x, hx, hle⟩ := hn
    obtain ⟨b, y, hy, he⟩ := htr n a x hx
    exact ⟨b, y, hy, he ▸ hle⟩
  obtain ⟨n0, b0, -⟩ := h1.exists
  have : Nonempty (Fin 𝒜.numCharts) := ⟨b0⟩
  have h2 : ∀ n, (∃ b, ∃ y ∈ K.compactPiece b, C ≤ ‖F n b y‖) → ∃ b y, y ∈ K.compactPiece b ∧ C ≤ ‖F n b y‖ :=
    fun n h => by obtain ⟨b, y, hy, h⟩ := h; exact ⟨b, y, hy, h⟩
  choose! bn yn hyn hF using h2
  obtain ⟨b, hb⟩ := Ultrafilter.eq_pure_of_finite (l.map bn)
  have hbn : ∀ᶠ n in (l : Filter ℕ), bn n = b := by
    have : ({b} : Set (Fin 𝒜.numCharts)) ∈ ((l.map bn : Ultrafilter (Fin 𝒜.numCharts)) : Filter (Fin 𝒜.numCharts)) := by
      rw [hb]; exact Filter.mem_pure.2 rfl
    exact this
  have hK : ∀ᶠ n in (l : Filter ℕ), yn n ∈ K.compactPiece b :=
    (h1.and hbn).mono fun n ⟨h, hb'⟩ => hb' ▸ hyn n h
  have hC : ∀ᶠ n in (l : Filter ℕ), C ≤ ‖F n b (yn n)‖ :=
    (h1.and hbn).mono fun n ⟨h, hb'⟩ => hb' ▸ hF n h
  obtain ⟨y, hy, hle⟩ := (K.isCompact b).ultrafilter_le_nhds (l.map yn) (by
    rw [Ultrafilter.coe_map, le_principal_iff]; exact hK)
  rw [Ultrafilter.coe_map] at hle
  have hT := (hlim b y hy yn hK hle).norm
  exact absurd (ge_of_tendsto hT hC) (not_le.2 (hG b y hy))

theorem tendsto_of_norm_sub_le_inv_succ {Z : Type} [NormedAddCommGroup Z] {l : Filter ℕ} (hl : l ≤ atTop)
    {f g : ℕ → Z} {z : Z} (hg : Tendsto g l (𝓝 z))
    (h : ∀ᶠ n in l, ‖f n - g n‖ ≤ 1 / ((n : ℝ) + 1)) : Tendsto f l (𝓝 z) := by
  have h0 : Tendsto (fun n => f n - g n) l (𝓝 0) :=
    squeeze_zero_norm' h (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hl)
  simpa using h0.add hg

end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem norm_act_of_mem_unitary {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {g : GaugeAmbientAlgebra r s} (hg : g ∈ unitary (GaugeAmbientAlgebra r s)) (v : V) :
    ‖P.groupAction g v‖ = ‖v‖ := by
  have h : ⟪P.groupAction g v, P.groupAction g v⟫ = ⟪v, v⟫ := by
    rw [hP.inner_groupAction_left, ← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul, Unitary.star_mul_self_of_mem hg,
      hP.groupAction_one, ContinuousLinearMap.one_apply]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem map_act_of_isBlock {P : QuaternionicRepresentation r s V} {π : V →L[ℝ] V} (h : P.IsEquivariantProjection π) (g : GaugeAmbientAlgebra r s) (v : V) :
    π (P.groupAction g v) = P.groupAction g (π v) := by
  have := congrArg (fun L : V →L[ℝ] V => L v) (h.2.2.2 g)
  simpa using this

theorem map_liftAct_of_isBlock {P : QuaternionicRepresentation r s V} {π : V →L[ℝ] V} (h : P.IsEquivariantProjection π) (k : SpinGaugeMonoid r s) (v : V) :
    π (P.positiveAction k v) = P.positiveAction k (π v) := by
  have h1 := congrArg (fun L : V →L[ℝ] V => L (P.groupAction k.2.2 v)) (h.2.2.1 k.1)
  simp only [ContinuousLinearMap.mul_apply] at h1
  simp only [QuaternionicRepresentation.positiveAction, ContinuousLinearMap.mul_apply, h1, map_act_of_isBlock h]

theorem norm_selfDualPart_map_eq_of_isometry (L : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (hL : ∀ ξ, ‖L ξ‖ = ‖ξ‖) (F F' : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)))
    (hF : ∀ i j, F' i j = L (F i j)) : ‖selfDualComponents _ F'‖ = ‖selfDualComponents _ F‖ := by
  have hc : ∀ k, selfDualComponents _ F' k = L (selfDualComponents _ F k) := by
    intro k
    fin_cases k <;> simp [selfDualComponents, cotangentTensorEntry, hF, map_add]
  have h2 : ‖selfDualComponents _ F'‖ ^ 2 = ‖selfDualComponents _ F‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun k _ => by rw [hc k, hL]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

end
end MonopoleEquations.GaugeInvariantOpenDomain
