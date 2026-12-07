import MonopoleEquations.WeightedAnalysis.HolonomyCentralizerFibreAlgebra
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace HolonomyCentralizer
open PlanarFieldEquations ModelDeformationComplex ModelDeformationComplex.CouplingPath

variable (D : CouplingPath)

theorem imaginaryUnitGauge_mul_torusExp_apply_fst (y : Fin 4 → ℝ) (θ : ℝ) (a : Fin 2) :
    imaginaryUnitGauge.1 a * (torusExp y θ).1 a = quaternionExpJ (θ * quaternionFactorCoords y a + Real.pi / 2) := by
  rw [← Pi.mul_apply imaginaryUnitGauge.1, ← Prod.fst_mul, imaginaryUnitGauge_mul_torusExp_fst]

theorem imI_eq_zero_and_imK_eq_zero_of_commute_quaternionExpJ {q : ℍ} {α : ℝ} (h : q * quaternionExpJ α = quaternionExpJ α * q) (hs : Real.sin α ≠ 0) :
    q.imI = 0 ∧ q.imK = 0 := by
  have h1 := congrArg (fun x : ℍ => x.imI) h
  have h3 := congrArg (fun x : ℍ => x.imK) h
  simp [quaternionExpJ] at h1 h3
  have e1 : Real.sin α * q.imI = 0 := by linarith
  have e3 : Real.sin α * q.imK = 0 := by linarith
  exact ⟨(mul_eq_zero.1 e1).resolve_left hs, (mul_eq_zero.1 e3).resolve_left hs⟩

theorem mul_comm_of_imI_imK_eq_zero {q p : ℍ} (h1 : q.imI = 0) (h3 : q.imK = 0) (hp1 : p.imI = 0) (hp3 : p.imK = 0) :
    q * p = p * q := by
  ext <;> simp [h1, h3, hp1, hp3] <;> ring

theorem mem_fibreAlgebraLimitSubspace (w : ModelFibreAlgebra) : w ∈ D.fibreAlgebraLimitSubspace ↔ fibreNegationSymmetry (fibreConj (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp D.path.exponentsStart Real.pi)) w) = w ∧
    fibreCommutator (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (torusVector (D.path.exponentsEnd - D.path.exponentsStart))) w = 0 := by
  simp [CouplingPath.fibreAlgebraLimitSubspace, Submodule.mem_inf, sub_eq_zero]

theorem gaugeToFibreAlgebra_mem_fibreAlgebraLimitSubspace_of_commute [Fact FieldComponentProperties] (hD : D.IsAdmissible) (s : ℝ) (g : GaugeAmbientAlgebra 2 2) (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2))
    (hc : g * (imaginaryUnitGauge * torusExp (D.path.exponentsAt s) Real.pi) = (imaginaryUnitGauge * torusExp (D.path.exponentsAt s) Real.pi) * g) :
    bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g ∈ D.fibreAlgebraLimitSubspace := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcj, -, -, -, -, hσ, -⟩ := (Fact.out : FieldComponentProperties)
  obtain ⟨-, hmul, hstar, -, -, -, -, hjA⟩ := fibreAlgebraGaugeGroupProperties 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary mulBilinearCLM mulBilinearCLM_apply
  obtain ⟨-, -, -, -, -, -, -, -, hnG, htu, -⟩ := frameChangeActionProperties_holds
  set Y := torusVector (D.path.exponentsEnd - D.path.exponentsStart) with hY
  have hq : ∀ a, g.1 a * quaternionExpJ (Real.pi * quaternionFactorCoords (D.path.exponentsAt s) a + Real.pi / 2) =
      quaternionExpJ (Real.pi * quaternionFactorCoords (D.path.exponentsAt s) a + Real.pi / 2) * g.1 a := by
    intro a
    have := congrArg (fun x => x.1 a) hc
    simpa only [Prod.fst_mul, Pi.mul_apply, imaginaryUnitGauge_mul_torusExp_apply_fst] using this
  have key : ∀ a, g.1 a * quaternionExpJ (Real.pi * quaternionFactorCoords D.path.exponentsStart a + Real.pi / 2) =
      quaternionExpJ (Real.pi * quaternionFactorCoords D.path.exponentsStart a + Real.pi / 2) * g.1 a ∧
      g.1 a * (InfinitesimalGaugeAlgebra.toGaugeAlgebra Y).1 a = (InfinitesimalGaugeAlgebra.toGaugeAlgebra Y).1 a * g.1 a := by
    intro a
    obtain ⟨hcen, -⟩ := quaternionFactorCoords_odd_const_and_separated D hD s a
    have hYa : (InfinitesimalGaugeAlgebra.toGaugeAlgebra Y).1 a = quaternionMk 0 0 (quaternionFactorCoords D.path.exponentsEnd a - quaternionFactorCoords D.path.exponentsStart a) 0 := by
      rw [InfinitesimalGaugeAlgebra.toGaugeAlgebra_fst]
      ext <;> simp [imaginaryQuaternion, hY, torusVector_apply_inl, quaternionFactorCoords_sub]
    by_cases hodd : ∃ n : ℤ, 2 * quaternionFactorCoords (D.path.exponentsAt s) a = 2 * n + 1
    · obtain ⟨n, hn⟩ := hodd
      have e := hcen n hn
      have es : quaternionFactorCoords (D.path.exponentsAt s) a = quaternionFactorCoords D.path.exponentsStart a := by rw [quaternionFactorCoords_exponentsAt, e]; ring
      have hqa := hq a
      rw [es] at hqa
      refine ⟨hqa, ?_⟩
      rw [hYa, e, sub_self]
      have : quaternionMk 0 0 0 0 = 0 := by ext <;> simp
      rw [this, mul_zero, zero_mul]
    · push Not at hodd
      have hs : Real.sin (Real.pi * quaternionFactorCoords (D.path.exponentsAt s) a + Real.pi / 2) ≠ 0 := by
        rw [Real.sin_add_pi_div_two]
        intro h0
        obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h0
        apply hodd k
        have e2 : Real.pi * (2 * quaternionFactorCoords (D.path.exponentsAt s) a - (2 * k + 1)) = 0 := by linear_combination 2 * hk
        have := (mul_eq_zero.1 e2).resolve_left Real.pi_ne_zero
        linarith
      obtain ⟨hI, hK⟩ := imI_eq_zero_and_imK_eq_zero_of_commute_quaternionExpJ (hq a) hs
      exact ⟨mul_comm_of_imI_imK_eq_zero hI hK (by simp [quaternionExpJ]) (by simp [quaternionExpJ]),
        by rw [hYa]; exact mul_comm_of_imI_imK_eq_zero hI hK (by simp) (by simp)⟩
  have h0u : imaginaryUnitGauge * torusExp D.path.exponentsStart Real.pi ∈ unitary (GaugeAmbientAlgebra 2 2) := Submonoid.mul_mem _ hnG (htu _ _)
  have hc0 : g * (imaginaryUnitGauge * torusExp D.path.exponentsStart Real.pi) = (imaginaryUnitGauge * torusExp D.path.exponentsStart Real.pi) * g := by
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · simp only [Prod.fst_mul, Pi.mul_apply, imaginaryUnitGauge_mul_torusExp_apply_fst]
      exact (key a).1
    · simp only [Prod.snd_mul, Pi.mul_apply]
      exact mul_comm _ _
  have hcY : InfinitesimalGaugeAlgebra.adjointAction g Y = Y := by
    apply InfinitesimalGaugeAlgebra.toGaugeAlgebra_injective
    rw [InfinitesimalGaugeAlgebra.toGaugeAlgebra_adjointAction]
    have : g * InfinitesimalGaugeAlgebra.toGaugeAlgebra Y = InfinitesimalGaugeAlgebra.toGaugeAlgebra Y * g :=
      Prod.ext (funext fun a => (key a).2) (funext fun b => mul_comm _ _)
    rw [this, mul_assoc, Unitary.mul_star_self_of_mem hg, mul_one]
  rw [mem_fibreAlgebraLimitSubspace]
  constructor
  · rw [(hcj _ _).1, ← hstar, ← hmul, ← hmul, hσ]
    congr 1
    set h0 := imaginaryUnitGauge * torusExp D.path.exponentsStart Real.pi with hh0
    calc imaginaryUnitGauge * (torusExp D.path.exponentsStart Real.pi * g * star (torusExp D.path.exponentsStart Real.pi)) * star imaginaryUnitGauge = h0 * g * star h0 := by
          rw [hh0, star_mul]; simp only [mul_assoc]
      _ = g * h0 * star h0 := by rw [← hc0]
      _ = g := by rw [mul_assoc, Unitary.mul_star_self_of_mem h0u, mul_one]
  · rw [(hcj _ _).2, (hjA g hg Y).1, hcY, sub_self]

theorem torusVector_smul (c : ℝ) (d : Fin 4 → ℝ) : torusVector (c • d) = c • torusVector d := by
  simp [torusVector, smul_add, smul_smul]

theorem fibreConj_torusExp_exponentsAt_eq_start [Fact FieldComponentProperties] (s : ℝ) (w : ModelFibreAlgebra) (hw : w ∈ D.fibreAlgebraLimitSubspace) (θ : ℝ) :
    fibreConj (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp (D.path.exponentsAt s) θ)) w = fibreConj (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp D.path.exponentsStart θ)) w := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcj, -⟩ := (Fact.out : FieldComponentProperties)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hjAL, -⟩ := fibreAlgebraOperationsContinuousLinear_holds 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary
  obtain ⟨-, hmul, hstar, hun, -⟩ := fibreAlgebraGaugeGroupProperties 2 2 MatterSpace bifundamentalDoubletFirstRep bifundamentalDoubletFirstRep_isQuaternionicUnitary mulBilinearCLM mulBilinearCLM_apply
  obtain ⟨-, -, -, -, -, -, -, -, -, htu, -⟩ := frameChangeActionProperties_holds
  rw [mem_fibreAlgebraLimitSubspace] at hw
  have hJ : (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (torusVector (D.path.exponentsEnd - D.path.exponentsStart))).mul w = w.mul (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (torusVector (D.path.exponentsEnd - D.path.exponentsStart))) := by
    have := hw.2
    rwa [(hcj _ _).2, sub_eq_zero] at this
  rw [torusExp_exponentsAt_eq_mul]
  set c := Real.smoothTransition s
  have hJc : (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (torusVector (c • (D.path.exponentsEnd - D.path.exponentsStart)))).mul w =
      w.mul (bifundamentalDoubletFirstRep.infinitesimalToFibreAlgebra (torusVector (c • (D.path.exponentsEnd - D.path.exponentsStart)))) := by
    obtain ⟨L, hL⟩ := hjAL
    rw [torusVector_smul, ← hL, map_smul, ← mulBilinearCLM_apply, ← mulBilinearCLM_apply]
    simp only [map_smul, ContinuousLinearMap.smul_apply, mulBilinearCLM_apply, hL, hJ]
  have hB := gaugeToFibreAlgebra_torusExp_commute_of_commute _ w hJc θ
  have hBB : (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp (c • (D.path.exponentsEnd - D.path.exponentsStart)) θ)).mul
      (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (star (torusExp (c • (D.path.exponentsEnd - D.path.exponentsStart)) θ))) = FibreAlgebra.mk 1 1 1 1 := by
    rw [hstar]; exact (hun _ (htu _ _)).1
  rw [(hcj _ _).1, (hcj _ _).1, ← hstar, ← hstar, star_mul, hmul, hmul]
  set A := bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp D.path.exponentsStart θ)
  set Bt := bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (torusExp (c • (D.path.exponentsEnd - D.path.exponentsStart)) θ)
  set S := bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (star (torusExp (c • (D.path.exponentsEnd - D.path.exponentsStart)) θ))
  set T := bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (star (torusExp D.path.exponentsStart θ))
  rw [modelFibreAlgebra_mul_assoc (A.mul Bt) w (S.mul T), modelFibreAlgebra_mul_assoc A Bt (w.mul (S.mul T)), ← modelFibreAlgebra_mul_assoc Bt w (S.mul T), hB,
    modelFibreAlgebra_mul_assoc w Bt (S.mul T), ← modelFibreAlgebra_mul_assoc Bt S T, hBB, modelFibreAlgebra_one_mul, ← modelFibreAlgebra_mul_assoc A w T]

end HolonomyCentralizer
end MonopoleEquations
