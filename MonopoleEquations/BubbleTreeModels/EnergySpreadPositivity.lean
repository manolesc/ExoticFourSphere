import MonopoleEquations.BubbleTreeModels.LocalMassScaleLimits
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChartTreeParameters
variable {r s k : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V} {T : BubbleTree B p.numWords k} {𝒟 : DeformationPath B} {ε₀ : ℝ}
  (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜)

omit [MeasurableSpace X] in
theorem integral_mul_energyDensity_le_energyFunctional (a : Fin 𝒜.numCharts) (v : Fin T.numVertices) {g : RealFourSpace → ℝ} (hg : ∀ u, 0 ≤ g u) :
    ∫ u, g u * (T.bubble v).energyDensity u ≤ (T.localModel M C a (some v)).energyFunctional g := by
  rw [energyFunctional_localModel_some]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun c _ => mul_nonneg ?_ (hg _))
  split_ifs; exacts [subtreeEnergy_nonneg c, le_rfl]

omit [MeasurableSpace X] in
theorem subtreeEnergy_mul_le_energyFunctional (a : Fin 𝒜.numCharts) (v : Fin T.numVertices) {g : RealFourSpace → ℝ} (hg : ∀ u, 0 ≤ g u) {c : Fin T.numVertices}
    (hc : T.parent c = some v) : T.descendantEnergy c * g (T.attachingPoint c) ≤ (T.localModel M C a (some v)).energyFunctional g := by
  rw [energyFunctional_localModel_some]
  have h1 : 0 ≤ ∫ u, g u * (T.bubble v).energyDensity u := integral_nonneg fun u => mul_nonneg (hg u) (sq_nonneg _)
  have h2 := Finset.single_le_sum (f := fun c => (if T.parent c = some v then T.descendantEnergy c else 0) * g (T.attachingPoint c))
    (fun c _ => mul_nonneg (by split_ifs; exacts [subtreeEnergy_nonneg c, le_rfl]) (hg _)) (Finset.mem_univ c)
  simp only [hc, if_true] at h2
  linarith

theorem exists_energySpread_pos [Fact LeftRightMulIsDoubleCover] [Fact TwoChartConnectionProperties] [FiniteDimensional ℝ V] (hP : P.IsQuaternionicUnitary) (hT : T.IsAdmissible 𝒟 ε₀)
    (hε : 0 < ε₀) {a : Fin 𝒜.numCharts} {v : Fin T.numVertices} (hv : T.basePoint v ∈ (𝒜.chart a).source) :
    ∃ y l, 0 < l ∧ 0 < (T.localModel M C a (some v)).energySpread y l := by
  set Λ := T.localModel M C a (some v) with hΛ
  obtain ⟨hbc, hi, h0⟩ := energyDensity_isBoundedContinuous_integrable_nonneg hP (hT.bubble_isInstanton v)
  obtain ⟨μ, hμ, hνμ⟩ := exists_finiteMeasure_of_density_add_atoms hbc hi h0 (fun c => if T.parent c = some v then T.descendantEnergy c else 0)
    (fun c => by split_ifs; exacts [subtreeEnergy_nonneg c, le_rfl]) T.attachingPoint Λ.energyFunctional (energyFunctional_localModel_some M C a v)
  have key : ∀ y l, 0 < Λ.localMass y l →
      (∀ w, 0 < Λ.energyFunctional fun u => unitBallBump (Λ.rescaledCoord y l u) * ‖Λ.rescaledCoord y l u - w‖ ^ 2) → 0 < Λ.energySpread y l := by
    intro y l h1 h2
    obtain ⟨w, hw⟩ := exists_energySpread_eq_localMass_mul_energyFunctional Λ hνμ y l h1.ne'
    rw [hw]; exact mul_pos h1 (h2 w)
  have gn : ∀ y l w u, 0 ≤ unitBallBump (Λ.rescaledCoord y l u) * ‖Λ.rescaledCoord y l u - w‖ ^ 2 := fun y l w u =>
    mul_nonneg (unitBallBump_nonneg _) (sq_nonneg _)
  have hres : ∀ y l u, Λ.rescaledCoord y l u = l⁻¹ • (Λ.frame y).inverse (u - y) := fun _ _ _ => rfl
  have hiso : ∀ y w, ‖(Λ.frame y).inverse w‖ = ‖w‖ := norm_frame_inverse_localModel_apply M C hT hv
  rcases hT.le_energy_or_flat_with_two_children v with hm | ⟨hen, c, c', hcc, hc, hc'⟩
  · obtain ⟨u0, hu0⟩ : ∃ u0, 0 < (T.bubble v).energyDensity u0 := by
      by_contra hne
      push Not at hne
      have : (T.bubble v).energy = 0 := by
        unfold TwoChartConnection.energy
        rw [show (T.bubble v).energyDensity = fun _ => 0 from funext fun u => le_antisymm (hne u) (h0 u)]
        simp
      linarith
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1
      ((hbc.1.continuousAt (x := u0)).eventually (lt_mem_nhds hu0))
    refine ⟨u0, 1, one_pos, key u0 1 ?_ fun w => ?_⟩
    · refine lt_of_lt_of_le ?_ (integral_mul_energyDensity_le_energyFunctional M C a v (g := fun u => unitBallBump (Λ.rescaledCoord u0 1 u))
        fun u => unitBallBump_nonneg _)
      refine integral_pos_of_continuous_of_nonneg_of_pos ((continuous_unitBallBump.comp (continuous_rescaledCoord Λ u0 1)).mul hbc.1)
        (fun u => mul_nonneg (unitBallBump_nonneg _) (h0 u)) ((isBoundedContinuous_unitBallBump.comp_continuous (continuous_rescaledCoord Λ u0 1)).integrable_mul hi)
        (u1 := u0) ?_
      rw [hres, sub_self, map_zero, smul_zero, unitBallBump_zero, one_mul]; exact hu0
    · refine lt_of_lt_of_le ?_ (integral_mul_energyDensity_le_energyFunctional M C a v (gn u0 1 w))
      set d := min δ 1 / 2 with hd
      have hd0 : 0 < d := by positivity
      have hdδ : d < δ := by rw [hd]; linarith [min_le_left δ 1]
      have hd1 : d < 2 := by rw [hd]; linarith [min_le_right δ 1]
      set e : RealFourSpace := EuclideanSpace.single 0 1
      have he : ‖e‖ = 1 := by simp [e]
      have hz : ∀ t : ℝ, Λ.rescaledCoord u0 1 (u0 + t • e) = t • (Λ.frame u0).inverse e := fun t => by
        rw [hres, inv_one, one_smul, add_sub_cancel_left, map_smul]
      have good : ∀ t : ℝ, |t| = d → Λ.rescaledCoord u0 1 (u0 + t • e) ≠ w →
          0 < ∫ u, unitBallBump (Λ.rescaledCoord u0 1 u) * ‖Λ.rescaledCoord u0 1 u - w‖ ^ 2 * (T.bubble v).energyDensity u := by
        intro t ht hne
        refine integral_pos_of_continuous_of_nonneg_of_pos (((continuous_unitBallBump.comp (continuous_rescaledCoord Λ u0 1)).mul
          (((continuous_rescaledCoord Λ u0 1).sub continuous_const).norm.pow 2)).mul hbc.1)
          (fun u => mul_nonneg (gn u0 1 w u) (h0 u))
          ((isBoundedContinuous_unitBallBump_mul (ψ := fun x => ‖x - w‖ ^ 2) (by fun_prop)).comp_continuous (continuous_rescaledCoord Λ u0 1) |>.integrable_mul hi)
          (u1 := u0 + t • e) ?_
        have hn : ‖Λ.rescaledCoord u0 1 (u0 + t • e)‖ = d := by
          rw [hz, norm_smul, hiso, he, mul_one, Real.norm_eq_abs, ht]
        refine mul_pos (mul_pos (unitBallBump_pos_of_norm_lt_two (by rw [hn]; exact hd1))
          (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) 2)) (hδ' ?_)
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs, ht]
        exact hdδ
      by_cases h1 : Λ.rescaledCoord u0 1 (u0 + d • e) = w
      · refine good (-d) (by rw [abs_neg, abs_of_pos hd0]) fun h2 => ?_
        rw [hz] at h1 h2
        have := h1.trans h2.symm
        rw [← sub_eq_zero, ← sub_smul] at this
        have hne : (Λ.frame u0).inverse e ≠ 0 := fun h => by
          have := hiso u0 e; rw [h, norm_zero, he] at this; exact one_ne_zero this.symm
        rcases smul_eq_zero.1 this with h | h
        · linarith
        · exact hne h
      · exact good d (abs_of_pos hd0) h1
  · have hs : ∀ w, ε₀ ≤ (T.bubble w).energy ∨ ∃ c c', c ≠ c' ∧ T.parent c = some w ∧ T.parent c' = some w :=
      fun w => (hT.le_energy_or_flat_with_two_children w).imp_right fun h => h.2
    have hlt : ∀ v u, T.parent v = some u → u < v := fun v u h => (hT.parent_lt_and_basePoint_eq v u h).1
    have mpos : ∀ c, 0 < T.descendantEnergy c := fun c => lt_of_lt_of_le hε
      (by rw [subtreeEnergy_eq_subtreeMass]; exact le_subtreeMass_of_le_or_branching hlt energy_bubble_nonneg hs c)
    have hatt : T.attachingPoint c ≠ T.attachingPoint c' := (hT.siblings_separated c c' hcc (hc.trans hc'.symm)).2 (by simp [hc])
    set l := 1 + ‖T.attachingPoint c‖ + ‖T.attachingPoint c'‖ with hl
    have hl0 : 0 < l := by positivity
    have hz : ∀ u, Λ.rescaledCoord 0 l u = l⁻¹ • (Λ.frame 0).inverse u := fun u => by rw [hres, sub_zero]
    have hn : ∀ u, ‖Λ.rescaledCoord 0 l u‖ = ‖u‖ / l := fun u => by
      rw [hz, norm_smul, hiso, Real.norm_of_nonneg (inv_nonneg.2 hl0.le), inv_mul_eq_div]
    have hb : ∀ x, x = c ∨ x = c' → 0 < unitBallBump (Λ.rescaledCoord 0 l (T.attachingPoint x)) := fun x hx => by
      refine unitBallBump_pos_of_norm_lt_two ?_
      rw [hn, div_lt_iff₀ hl0]
      rcases hx with h | h <;> rw [h] <;> nlinarith [norm_nonneg (T.attachingPoint c), norm_nonneg (T.attachingPoint c')]
    refine ⟨0, l, hl0, key 0 l ?_ fun w => ?_⟩
    · refine lt_of_lt_of_le (mul_pos (mpos c) (hb c (.inl rfl)))
        (subtreeEnergy_mul_le_energyFunctional M C a v (g := fun u => unitBallBump (Λ.rescaledCoord 0 l u)) (fun u => unitBallBump_nonneg _) hc)
    · have hinj : Λ.rescaledCoord 0 l (T.attachingPoint c) ≠ Λ.rescaledCoord 0 l (T.attachingPoint c') := fun h => by
        rw [hz, hz] at h
        have h2 := congrArg (fun x => ‖x‖) (sub_eq_zero.2 h)
        rw [← smul_sub, ← map_sub, norm_smul, hiso, norm_zero] at h2
        rcases mul_eq_zero.1 h2 with h3 | h3
        · exact (inv_ne_zero hl0.ne') (norm_eq_zero.1 h3)
        · exact hatt (sub_eq_zero.1 (norm_eq_zero.1 h3))
      have pt : ∀ x, x = c ∨ x = c' → Λ.rescaledCoord 0 l (T.attachingPoint x) ≠ w → T.parent x = some v →
          0 < Λ.energyFunctional fun u => unitBallBump (Λ.rescaledCoord 0 l u) * ‖Λ.rescaledCoord 0 l u - w‖ ^ 2 := fun x hx hne hpx =>
        lt_of_lt_of_le (mul_pos (mpos x) (mul_pos (hb x hx) (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) 2)))
          (subtreeEnergy_mul_le_energyFunctional M C a v (gn 0 l w) hpx)
      by_cases h1 : Λ.rescaledCoord 0 l (T.attachingPoint c) = w
      · exact pt c' (.inr rfl) (fun h2 => hinj (h1.trans h2.symm)) hc'
      · exact pt c (.inl rfl) h1 hc

end ChartTreeParameters
end MonopoleEquations
