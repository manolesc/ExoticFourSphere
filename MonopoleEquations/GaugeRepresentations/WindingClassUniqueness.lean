import MonopoleEquations.GaugeRepresentations.BasePointOrbitFree
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace BasePointOrbitDistance
open PlanarFieldEquations QuaternionStarNorm

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepIsQuaternionicUnitary

theorem norm_quaternionExpJ (α : ℝ) : ‖quaternionExpJ α‖ = 1 := norm_eq_one_of_sum_sq_eq_one (by simp [quaternionExpJ, Real.cos_sq_add_sin_sq])

theorem quaternionMul_quaternionMul_star {p : ℍ} (hp : ‖p‖ = 1) (x : MatterSpace) : bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.quaternionMul (star p) x) = x := by
  rw [← ContinuousLinearMap.mul_apply, ← bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul, (quaternion_mul_star_self_eq_one_iff_norm p).2 hp, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]; rfl

theorem norm_sub_quaternionMul_eq_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) (x y : MatterSpace) :
    ‖x - bifundamentalDoubletFirstRep.quaternionMul p y‖ = ‖bifundamentalDoubletFirstRep.quaternionMul (star p) x - y‖ := by
  have hs : ‖star p‖ = 1 := by rw [norm_star, hp]
  have e : bifundamentalDoubletFirstRep.quaternionMul (star p) x - y = bifundamentalDoubletFirstRep.quaternionMul (star p) (x - bifundamentalDoubletFirstRep.quaternionMul p y) := by
    rw [map_sub]; congr 1
    have := quaternionMul_quaternionMul_star hs y; rw [star_star] at this; exact this.symm
  rw [e, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_quaternionMul, hs, one_mul]

theorem groupAction_quaternionMul_apply (g : GaugeAmbientAlgebra 2 2) (a : ℍ) (x : MatterSpace) :
    bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.quaternionMul a x) = bifundamentalDoubletFirstRep.quaternionMul a (bifundamentalDoubletFirstRep.groupAction g x) := by
  have := congrArg (fun T => T x) (bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_commute_quaternionMul g a); simpa using this

theorem groupAction_mul_apply (g h : GaugeAmbientAlgebra 2 2) (x : MatterSpace) : bifundamentalDoubletFirstRep.groupAction (g * h) x = bifundamentalDoubletFirstRep.groupAction g (bifundamentalDoubletFirstRep.groupAction h x) := by
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.groupAction_mul]; rfl

theorem quaternionMul_apply (a : ℍ) (v : MatterSpace) (i : BifundamentalIndex ⊕ Fin 2) : bifundamentalDoubletFirstRep.quaternionMul a v i = a * v i := rfl

theorem imaginaryUnitGauge_mem_unitary : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [mem_unitary_iff]
  refine ⟨fun a => ?_, fun b => ?_⟩
  · fin_cases a <;> simp [imaginaryUnitGauge, norm_imaginaryUnits]
  · fin_cases b <;> simp [imaginaryUnitGauge]

theorem groupAction_imaginaryUnitGauge_basePointSpinor : bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge basePointSpinor = bifundamentalDoubletFirstRep.quaternionMul (-imaginaryUnits 1) basePointSpinor := by
  refine PiLp.ext fun i => ?_
  rcases i with ⟨a, k⟩ | b
  · rw [groupAction_basePointSpinor_inl, quaternionMul_apply]
    fin_cases a <;> fin_cases k <;> ext <;>
      simp [bifundamentalActBasePoint, imaginaryUnitGauge, conjImMatrix, imCoords, imaginaryUnits, complexMulMatrix, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, basePointSpinor_inl, basePointBifundamentalCoeff]
  · rw [groupAction_basePointSpinor_inr, quaternionMul_apply]
    fin_cases b <;> ext <;> simp [imaginaryUnitGauge, complexMulMatrix, imaginaryUnits, basePointSpinor_inr_zero, basePointSpinor_inr_one]

theorem quaternionMul_quaternionExpJ_neg_pi_div_two (h : GaugeAmbientAlgebra 2 2) :
    bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-(2 * Real.pi) / 4)) (bifundamentalDoubletFirstRep.groupAction h basePointSpinor) = bifundamentalDoubletFirstRep.groupAction (h * imaginaryUnitGauge) basePointSpinor := by
  have e : quaternionExpJ (-(2 * Real.pi) / 4) = -imaginaryUnits 1 := by
    have : -(2 * Real.pi) / 4 = -(Real.pi / 2) := by ring
    rw [this]; ext <;> simp [quaternionExpJ, imaginaryUnits]
  rw [e, groupAction_mul_apply, groupAction_imaginaryUnitGauge_basePointSpinor, groupAction_quaternionMul_apply]

theorem exists_sign_norm_sub_le_of_mem_unitary {H : GaugeAmbientAlgebra 2 2} (hH : H ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    ∃ e, IsSign e ∧ ‖H.1 1 - (e : ℍ)‖ ≤ 4 * ‖bifundamentalDoubletFirstRep.groupAction H basePointSpinor - basePointSpinor‖ := by
  obtain ⟨γ, hγ, h1, h2⟩ := exists_mem_unitary_norm_sub_le_of_groupAction hH
  obtain ⟨e1, e2, s1, s2, rfl⟩ := (QuaternionicRepresentationFacts.bifundamentalDoubletFirstRepKernel γ hγ).1 h1
  refine ⟨e2, s2, le_trans ?_ h2⟩
  calc ‖H.1 1 - (e2 : ℍ)‖ = ‖(H - centralElement ![e1, e2] ![(e1 : ℂ), (e1 : ℂ)]).1 1‖ := by simp [centralElement]
    _ ≤ ‖(H - centralElement ![e1, e2] ![(e1 : ℂ), (e1 : ℂ)]).1‖ := norm_le_pi_norm _ 1
    _ ≤ _ := norm_fst_le _

theorem exp_ofReal_two_pi_mul_I : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_two_pi_mul_I]; push_cast; ring_nf

theorem norm_sub_le_norm_sub_left_add_norm_sub_left (P X Y : MatterSpace) : ‖X - Y‖ ≤ ‖P - X‖ + ‖P - Y‖ := by
  calc ‖X - Y‖ = ‖(P - Y) - (P - X)‖ := by congr 1; abel
    _ ≤ ‖P - Y‖ + ‖P - X‖ := norm_sub_le _ _
    _ = _ := add_comm _ _

theorem exists_sign_norm_monodromy_sub_le {δ R : ℝ} {Φ : ℂ → MatterSpace} {g : ℝ → GaugeAmbientAlgebra 2 2} (hu : ∀ θ, g θ ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hc : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), ‖Φ (R * Complex.exp (θ * Complex.I)) -
      bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-θ / 4)) (bifundamentalDoubletFirstRep.groupAction (g θ) basePointSpinor)‖ < δ) :
    ∃ s, IsSign s ∧ ‖(g (2 * Real.pi)).1 1 * imaginaryUnits 1 - s • (g 0).1 1‖ ≤ 8 * δ := by
  have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have h0 := hc 0 ⟨le_rfl, hπ⟩
  have h2 := hc (2 * Real.pi) ⟨hπ, le_rfl⟩
  have e0 : quaternionExpJ (-(0 : ℝ) / 4) = 1 := by ext <;> simp [quaternionExpJ]
  rw [e0, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one] at h0
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, ContinuousLinearMap.one_apply] at h0
  rw [exp_ofReal_two_pi_mul_I, quaternionMul_quaternionExpJ_neg_pi_div_two] at h2
  set H := star (g 0) * (g (2 * Real.pi) * imaginaryUnitGauge) with hHdef
  have hH : H ∈ unitary (GaugeAmbientAlgebra 2 2) :=
    Submonoid.mul_mem _ (Unitary.star_mem (hu 0)) (Submonoid.mul_mem _ (hu _) imaginaryUnitGauge_mem_unitary)
  have hAct : bifundamentalDoubletFirstRep.groupAction (g 0) (bifundamentalDoubletFirstRep.groupAction H basePointSpinor) = bifundamentalDoubletFirstRep.groupAction (g (2 * Real.pi) * imaginaryUnitGauge) basePointSpinor := by
    rw [← groupAction_mul_apply, hHdef, ← mul_assoc, Unitary.mul_star_self_of_mem (hu 0), one_mul]
  have hd : ‖bifundamentalDoubletFirstRep.groupAction H basePointSpinor - basePointSpinor‖ ≤ 2 * δ := by
    rw [← bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction (hu 0), map_sub, hAct]
    have := norm_sub_le_norm_sub_left_add_norm_sub_left (Φ (↑R * 1)) (bifundamentalDoubletFirstRep.groupAction (g (2 * Real.pi) * imaginaryUnitGauge) basePointSpinor) (bifundamentalDoubletFirstRep.groupAction (g 0) basePointSpinor)
    linarith
  obtain ⟨e, he, hn⟩ := exists_sign_norm_sub_le_of_mem_unitary hH
  refine ⟨e, he, ?_⟩
  have hH1 : H.1 1 = star ((g 0).1 1) * ((g (2 * Real.pi)).1 1 * imaginaryUnits 1) := by simp [hHdef, imaginaryUnitGauge]
  have hg0 : ‖(g 0).1 1‖ = 1 := ((mem_unitary_iff _).1 (hu 0)).1 1
  calc ‖(g (2 * Real.pi)).1 1 * imaginaryUnits 1 - e • (g 0).1 1‖ = ‖(g 0).1 1 * (H.1 1 - e)‖ := by
        rw [hH1, mul_sub, ← mul_assoc, (quaternion_mul_star_self_eq_one_iff_norm _).2 hg0, one_mul, Quaternion.mul_coe_eq_smul]
    _ = ‖H.1 1 - e‖ := by rw [norm_mul, hg0, one_mul]
    _ ≤ 8 * δ := by linarith

theorem hasWindingClass_groupAction {δ R w : ℝ} {Φ : ℂ → MatterSpace} {g : ℂ → GaugeAmbientAlgebra 2 2} (hg : Continuous g)
    (hu : ∀ u, g u ∈ unitary (GaugeAmbientAlgebra 2 2)) (h : HasWindingClass w R δ Φ) :
    HasWindingClass w R δ fun u => bifundamentalDoubletFirstRep.groupAction (g u) (Φ u) := by
  obtain ⟨g0, hc, hu0, hd, hw⟩ := h
  have hcirc : Continuous fun θ : ℝ => (R : ℂ) * Complex.exp (θ * Complex.I) := by fun_prop
  refine ⟨fun θ => g (R * Complex.exp (θ * Complex.I)) * g0 θ, (hg.comp hcirc).mul hc,
    fun θ => Submonoid.mul_mem _ (hu _) (hu0 θ), fun θ hθ => ?_, ?_⟩
  · simp only
    rw [groupAction_mul_apply, ← groupAction_quaternionMul_apply, ← map_sub, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction (hu _)]
    exact hd θ hθ
  · simp only [Prod.fst_mul, Pi.mul_apply, exp_ofReal_two_pi_mul_I, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    have hc1 : ‖(g (↑R * 1)).1 1‖ = 1 := ((mem_unitary_iff _).1 (hu _)).1 1
    rw [mul_assoc, ← mul_smul_comm, ← mul_sub, norm_mul, hc1, one_mul]
    exact hw

theorem sign_eq_of_norm_smul_sub_smul_lt_two {s w : ℝ} (hs : IsSign s) (hw : IsSign w) {a : ℍ} (ha : ‖a‖ = 1)
    (h : ‖s • a - w • a‖ < 2) : s = w := by
  rw [← sub_smul, norm_smul, ha, mul_one, Real.norm_eq_abs] at h
  rcases hs with rfl | rfl <;> rcases hw with rfl | rfl <;> first | rfl | (norm_num at h)

theorem norm_eq_one_of_isSign {e : ℝ} (he : IsSign e) : ‖e‖ = 1 := by rcases he with rfl | rfl <;> norm_num

theorem abs_re_le_norm (x : ℍ) : |x.re| ≤ ‖x‖ := by
  have h := quaternion_norm_sq_eq_coords x
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by rw [sq_abs, h]; linarith [sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK])

theorem norm_sub_smul_eq_norm_star_mul_sub {a b : ℍ} (ha : ‖a‖ = 1) (ε : ℝ) : ‖b - ε • a‖ = ‖star a * b - ε‖ := by
  calc ‖b - ε • a‖ = ‖a * (star a * b - ε)‖ := by
        rw [mul_sub, ← mul_assoc, (quaternion_mul_star_self_eq_one_iff_norm a).2 ha, one_mul, Quaternion.mul_coe_eq_smul]
    _ = _ := by rw [norm_mul, ha, one_mul]

theorem hasWindingClass_unique {δ R w w' : ℝ} {Φ : ℂ → MatterSpace} (hδ : δ ≤ 1 / 64) (hw : IsSign w) (hw' : IsSign w')
    (h : HasWindingClass w R δ Φ) (h' : HasWindingClass w' R δ Φ) : w = w' := by
  obtain ⟨g, hgc, hgu, hgd, hgw⟩ := h
  obtain ⟨g', hgc', hgu', hgd', hgw'⟩ := h'
  have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hδ0 : 0 < δ := lt_of_le_of_lt (norm_nonneg _) (hgd 0 ⟨le_rfl, hπ⟩)
  have un : ∀ (k : ℝ → GaugeAmbientAlgebra 2 2), (∀ θ, k θ ∈ unitary (GaugeAmbientAlgebra 2 2)) → ∀ θ, ‖(k θ).1 1‖ = 1 :=
    fun k hk θ => ((mem_unitary_iff _).1 (hk θ)).1 1
  obtain ⟨s, hs, hsn⟩ := exists_sign_norm_monodromy_sub_le hgu hgd
  obtain ⟨s', hs', hsn'⟩ := exists_sign_norm_monodromy_sub_le hgu' hgd'
  have sw : s = w := sign_eq_of_norm_smul_sub_smul_lt_two hs hw (un g hgu 0) (by
    have := norm_sub_le_norm_sub_add_norm_sub (s • (g 0).1 1) ((g (2 * Real.pi)).1 1 * imaginaryUnits 1) (w • (g 0).1 1)
    rw [norm_sub_rev (s • (g 0).1 1) ((g (2 * Real.pi)).1 1 * imaginaryUnits 1)] at this
    linarith)
  have sw' : s' = w' := sign_eq_of_norm_smul_sub_smul_lt_two hs' hw' (un g' hgu' 0) (by
    have := norm_sub_le_norm_sub_add_norm_sub (s' • (g' 0).1 1) ((g' (2 * Real.pi)).1 1 * imaginaryUnits 1) (w' • (g' 0).1 1)
    rw [norm_sub_rev (s' • (g' 0).1 1) ((g' (2 * Real.pi)).1 1 * imaginaryUnits 1)] at this
    linarith)
  subst sw sw'
  have near : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), ∃ ε, IsSign ε ∧
      ‖star ((g θ).1 1) * (g' θ).1 1 - ε‖ ≤ 8 * δ := by
    intro θ hθ
    have hH : star (g θ) * g' θ ∈ unitary (GaugeAmbientAlgebra 2 2) :=
      Submonoid.mul_mem _ (Unitary.star_mem (hgu θ)) (hgu' θ)
    obtain ⟨ε, hε, hn⟩ := exists_sign_norm_sub_le_of_mem_unitary hH
    refine ⟨ε, hε, ?_⟩
    have e1 : (star (g θ) * g' θ).1 1 = star ((g θ).1 1) * (g' θ).1 1 := by simp
    have hd : ‖bifundamentalDoubletFirstRep.groupAction (star (g θ) * g' θ) basePointSpinor - basePointSpinor‖ ≤ 2 * δ := by
      rw [← bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_groupAction (hgu θ), map_sub, ← groupAction_mul_apply, ← mul_assoc,
        Unitary.mul_star_self_of_mem (hgu θ), one_mul]
      have t := norm_sub_le_norm_sub_left_add_norm_sub_left (Φ (R * Complex.exp (θ * Complex.I)))
        (bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-θ / 4)) (bifundamentalDoubletFirstRep.groupAction (g' θ) basePointSpinor)) (bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-θ / 4)) (bifundamentalDoubletFirstRep.groupAction (g θ) basePointSpinor))
      rw [← map_sub, bifundamentalDoubletFirstRep_isQuaternionicUnitary.norm_quaternionMul, norm_quaternionExpJ, one_mul] at t
      linarith [hgd θ hθ, hgd' θ hθ]
    rw [e1] at hn; linarith
  obtain ⟨ε0, hε0, hn0⟩ := near 0 ⟨le_rfl, hπ⟩
  obtain ⟨ε2, hε2, hn2⟩ := near (2 * Real.pi) ⟨hπ, le_rfl⟩
  have same : ε0 = ε2 := by
    let f : ℝ → ℝ := fun θ => (star ((g θ).1 1) * (g' θ).1 1).re
    have fc : Continuous f := by
      have c1 : Continuous fun θ => (g θ).1 1 := (continuous_apply 1).comp (continuous_fst.comp hgc)
      have c2 : Continuous fun θ => (g' θ).1 1 := (continuous_apply 1).comp (continuous_fst.comp hgc')
      exact Quaternion.continuous_re.comp (c1.star.mul c2)
    have away : ∀ θ, ∀ ε : ℝ, ‖star ((g θ).1 1) * (g' θ).1 1 - (ε : ℍ)‖ ≤ 8 * δ → |f θ - ε| ≤ 1 / 8 := by
      intro θ ε hn
      have := abs_re_le_norm (star ((g θ).1 1) * (g' θ).1 1 - (ε : ℍ))
      simp only [Quaternion.re_sub, Quaternion.re_coe] at this
      exact le_trans this (by linarith)
    have nz : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), f θ ≠ 0 := by
      intro θ hθ h0
      obtain ⟨ε, hε, hn⟩ := near θ hθ
      have := away θ ε hn
      rw [h0] at this
      rcases hε with rfl | rfl <;> norm_num at this
    have a0 := abs_le.1 (away 0 ε0 hn0)
    have a2 := abs_le.1 (away _ ε2 hn2)
    rcases hε0 with rfl | rfl <;> rcases hε2 with rfl | rfl
    · rfl
    · obtain ⟨θ, hθ, hf⟩ := intermediate_value_Icc' hπ fc.continuousOn
        (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Icc (f (2 * Real.pi)) (f 0))
      exact absurd hf (nz θ hθ)
    · obtain ⟨θ, hθ, hf⟩ := intermediate_value_Icc hπ fc.continuousOn
        (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Icc (f 0) (f (2 * Real.pi)))
      exact absurd hf (nz θ hθ)
    · rfl
  subst same
  rw [← norm_sub_smul_eq_norm_star_mul_sub (un g hgu 0)] at hn0
  rw [← norm_sub_smul_eq_norm_star_mul_sub (un g hgu _)] at hn2
  have hj : ‖imaginaryUnits 1‖ = 1 := norm_imaginaryUnits 1
  have d1 : ‖s • (g' 0).1 1 - s • (ε0 • (g 0).1 1)‖ ≤ 8 * δ := by
    rw [← smul_sub, norm_smul, norm_eq_one_of_isSign hs, one_mul]; exact hn0
  have d2 : ‖s • (ε0 • (g 0).1 1) - ε0 • ((g (2 * Real.pi)).1 1 * imaginaryUnits 1)‖ ≤ 8 * δ := by
    rw [smul_comm, ← smul_sub, norm_smul, norm_eq_one_of_isSign hε0, one_mul, norm_sub_rev]; exact hsn
  have d3 : ‖ε0 • ((g (2 * Real.pi)).1 1 * imaginaryUnits 1) - (g' (2 * Real.pi)).1 1 * imaginaryUnits 1‖ ≤ 8 * δ := by
    rw [← smul_mul_assoc, ← sub_mul, norm_mul, hj, mul_one, norm_sub_rev]; exact hn2
  have t1 := norm_sub_le_norm_sub_add_norm_sub (s • (g' 0).1 1) (s • (ε0 • (g 0).1 1))
    (ε0 • ((g (2 * Real.pi)).1 1 * imaginaryUnits 1))
  have t2 := norm_sub_le_norm_sub_add_norm_sub (s • (g' 0).1 1) (ε0 • ((g (2 * Real.pi)).1 1 * imaginaryUnits 1))
    ((g' (2 * Real.pi)).1 1 * imaginaryUnits 1)
  have t3 := norm_sub_le_norm_sub_add_norm_sub (s • (g' 0).1 1) ((g' (2 * Real.pi)).1 1 * imaginaryUnits 1)
    (s' • (g' 0).1 1)
  exact sign_eq_of_norm_smul_sub_smul_lt_two hs hs' (un g' hgu' 0) (by linarith)

end BasePointOrbitDistance
end MonopoleEquations
