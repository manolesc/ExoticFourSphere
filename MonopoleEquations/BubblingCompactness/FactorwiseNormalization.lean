import MonopoleEquations.BubblingCompactness.TopologicalChargeIntegrality
open scoped ContDiff Topology Quaternion
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace FactorwiseNormalization
variable {r s : ℕ}

theorem eq_one_of_nonneg_of_mul_self_eq_one {x : ℝ} (h0 : 0 ≤ x) (h : x * x = 1) : x = 1 := by nlinarith

theorem quaternion_star_mul_eq_one_iff_norm_eq_one (a : ℍ) : (star a * a = 1 ∧ a * star a = 1) ↔ ‖a‖ = 1 := by
  constructor
  · rintro ⟨h, -⟩
    have h1 : ‖star a * a‖ = 1 := by rw [h]; simp
    rw [norm_mul, norm_star] at h1
    exact eq_one_of_nonneg_of_mul_self_eq_one (norm_nonneg a) h1
  · intro h
    have h2 : Quaternion.normSq a = 1 := by rw [Quaternion.normSq_eq_norm_mul_self, h]; simp
    rw [Quaternion.star_mul_self, Quaternion.self_mul_star, h2]; simp

theorem complex_star_mul_eq_one_iff_norm_eq_one (a : ℂ) : (star a * a = 1 ∧ a * star a = 1) ↔ ‖a‖ = 1 := by
  constructor
  · rintro ⟨h, -⟩
    have h1 : ‖star a * a‖ = 1 := by rw [h]; simp
    rw [norm_mul, norm_star] at h1
    exact eq_one_of_nonneg_of_mul_self_eq_one (norm_nonneg a) h1
  · intro h
    rw [Complex.star_def, Complex.conj_mul', Complex.mul_conj', h]; simp

theorem mem_unitary_iff_norm_eq_one (a : GaugeAmbientAlgebra r s) :
    a ∈ unitary (GaugeAmbientAlgebra r s) ↔ (∀ i, ‖a.1 i‖ = 1) ∧ ∀ j, ‖a.2 j‖ = 1 := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Unitary.mem_iff.1 h
    refine ⟨fun i => (quaternion_star_mul_eq_one_iff_norm_eq_one _).1 ⟨?_, ?_⟩, fun j => (complex_star_mul_eq_one_iff_norm_eq_one _).1 ⟨?_, ?_⟩⟩
    · exact congrFun (congrArg Prod.fst h1) i
    · exact congrFun (congrArg Prod.fst h2) i
    · exact congrFun (congrArg Prod.snd h1) j
    · exact congrFun (congrArg Prod.snd h2) j
  · rintro ⟨h1, h2⟩
    refine Unitary.mem_iff.2 ⟨Prod.ext (funext fun i => ((quaternion_star_mul_eq_one_iff_norm_eq_one _).2 (h1 i)).1)
      (funext fun j => ((complex_star_mul_eq_one_iff_norm_eq_one _).2 (h2 j)).1), Prod.ext (funext fun i => ((quaternion_star_mul_eq_one_iff_norm_eq_one _).2 (h1 i)).2)
      (funext fun j => ((complex_star_mul_eq_one_iff_norm_eq_one _).2 (h2 j)).2)⟩

theorem norm_fst_apply_le (a : GaugeAmbientAlgebra r s) (i : Fin r) : ‖a.1 i‖ ≤ ‖a‖ :=
  (norm_le_pi_norm a.1 i).trans (norm_fst_le a)
theorem norm_snd_apply_le (a : GaugeAmbientAlgebra r s) (j : Fin s) : ‖a.2 j‖ ≤ ‖a‖ :=
  (norm_le_pi_norm a.2 j).trans (norm_snd_le a)

theorem pi_norm_eq_of_forall_norm_eq {ι : Type} [Fintype ι] {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (f : ι → E) (g : ι → F) (h : ∀ i, ‖f i‖ = ‖g i‖) : ‖f‖ = ‖g‖ :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (h i).le.trans (norm_le_pi_norm g i))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (h i).ge.trans (norm_le_pi_norm f i))

theorem norm_eq_of_forall_norm_eq (a b : GaugeAmbientAlgebra r s) (h1 : ∀ i, ‖a.1 i‖ = ‖b.1 i‖) (h2 : ∀ j, ‖a.2 j‖ = ‖b.2 j‖) :
    ‖a‖ = ‖b‖ := by
  rw [Prod.norm_def, Prod.norm_def, pi_norm_eq_of_forall_norm_eq a.1 b.1 h1, pi_norm_eq_of_forall_norm_eq a.2 b.2 h2]

theorem norm_le_one_of_mem_unitary {u : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) : ‖u‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := (mem_unitary_iff_norm_eq_one u).1 hu
  rw [Prod.norm_def]
  exact max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (h1 i).le)
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (h2 j).le)

theorem isClosed_coe_unitary : IsClosed (unitary (GaugeAmbientAlgebra r s) : Set (GaugeAmbientAlgebra r s)) := by
  have : (unitary (GaugeAmbientAlgebra r s) : Set (GaugeAmbientAlgebra r s)) =
      (⋂ i, {a : GaugeAmbientAlgebra r s | ‖a.1 i‖ = 1}) ∩ ⋂ j, {a : GaugeAmbientAlgebra r s | ‖a.2 j‖ = 1} := by
    ext a
    simp only [SetLike.mem_coe, mem_unitary_iff_norm_eq_one, mem_inter_iff, mem_iInter, Set.mem_ofPred_eq]
  rw [this]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_eq ?_ continuous_const)
    (isClosed_iInter fun j => isClosed_eq ?_ continuous_const) <;> fun_prop

theorem isCompact_unitary : IsCompact (unitary (GaugeAmbientAlgebra r s) : Set (GaugeAmbientAlgebra r s)) := by
  have : FiniteDimensional ℝ (GaugeAmbientAlgebra r s) := inferInstance
  have : ProperSpace (GaugeAmbientAlgebra r s) := FiniteDimensional.proper ℝ _
  refine Metric.isCompact_of_isClosed_isBounded isClosed_coe_unitary ?_
  refine (isBounded_iff_forall_norm_le).2 ⟨1, fun u hu => norm_le_one_of_mem_unitary hu⟩

theorem quaternion_inv_norm_smul_eq_self {x : ℍ} (h : ‖x‖ = 1) : ‖x‖⁻¹ • x = x := by simp [h]
theorem complex_inv_norm_smul_eq_self {x : ℂ} (h : ‖x‖ = 1) : ‖x‖⁻¹ • x = x := by simp [h]

theorem factorwiseNormalize_eq_self_of_mem_unitary {u : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) : GaugeAmbientAlgebra.factorwiseNormalize u = u := by
  obtain ⟨h1, h2⟩ := (mem_unitary_iff_norm_eq_one u).1 hu
  exact Prod.ext (funext fun i => quaternion_inv_norm_smul_eq_self (h1 i)) (funext fun j => complex_inv_norm_smul_eq_self (h2 j))

theorem norm_unitary_mul {u : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) (a : GaugeAmbientAlgebra r s) : ‖u * a‖ = ‖a‖ := by
  obtain ⟨h1, h2⟩ := (mem_unitary_iff_norm_eq_one u).1 hu
  refine norm_eq_of_forall_norm_eq _ _ (fun i => ?_) (fun j => ?_)
  · show ‖u.1 i * a.1 i‖ = _
    rw [norm_mul, h1, one_mul]
  · show ‖u.2 j * a.2 j‖ = _
    rw [norm_mul, h2, one_mul]

theorem norm_mul_unitary {u : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) (a : GaugeAmbientAlgebra r s) : ‖a * u‖ = ‖a‖ := by
  obtain ⟨h1, h2⟩ := (mem_unitary_iff_norm_eq_one u).1 hu
  refine norm_eq_of_forall_norm_eq _ _ (fun i => ?_) (fun j => ?_)
  · show ‖a.1 i * u.1 i‖ = _
    rw [norm_mul, h1, mul_one]
  · show ‖a.2 j * u.2 j‖ = _
    rw [norm_mul, h2, mul_one]

theorem isOpen_unitaryThickening (c : ℝ) : IsOpen (GaugeAmbientAlgebra.unitaryThickening r s c) := by
  have : GaugeAmbientAlgebra.unitaryThickening r s c = ⋃ u ∈ (unitary (GaugeAmbientAlgebra r s) : Set (GaugeAmbientAlgebra r s)), ball u c := by
    ext a
    simp [GaugeAmbientAlgebra.unitaryThickening, dist_eq_norm]
  rw [this]
  exact isOpen_biUnion fun _ _ => isOpen_ball

theorem forall_ne_zero_of_mem_unitaryThickening_one {a : GaugeAmbientAlgebra r s} (ha : a ∈ GaugeAmbientAlgebra.unitaryThickening r s 1) : (∀ i, a.1 i ≠ 0) ∧ ∀ j, a.2 j ≠ 0 := by
  obtain ⟨u, hu, h⟩ := ha
  obtain ⟨h1, h2⟩ := (mem_unitary_iff_norm_eq_one u).1 hu
  constructor
  · intro i h0
    have := (norm_fst_apply_le (a - u) i).trans_lt h
    have e : (a - u).1 i = a.1 i - u.1 i := rfl
    rw [e, h0, zero_sub, norm_neg, h1] at this
    exact lt_irrefl _ this
  · intro j h0
    have := (norm_snd_apply_le (a - u) j).trans_lt h
    have e : (a - u).2 j = a.2 j - u.2 j := rfl
    rw [e, h0, zero_sub, norm_neg, h2] at this
    exact lt_irrefl _ this

theorem factorwiseNormalize_mem_unitary {a : GaugeAmbientAlgebra r s} (ha : a ∈ GaugeAmbientAlgebra.unitaryThickening r s 1) : GaugeAmbientAlgebra.factorwiseNormalize a ∈ unitary (GaugeAmbientAlgebra r s) := by
  obtain ⟨h1, h2⟩ := forall_ne_zero_of_mem_unitaryThickening_one ha
  refine (mem_unitary_iff_norm_eq_one _).2 ⟨fun i => ?_, fun j => ?_⟩
  · show ‖‖a.1 i‖⁻¹ • a.1 i‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h1 i))]
  · show ‖‖a.2 j‖⁻¹ • a.2 j‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h2 j))]

theorem contDiffAt_inv_norm_smul {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {x : F} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : F => ‖y‖⁻¹ • y) x :=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id

theorem contDiffOn_factorwiseNormalize : ContDiffOn ℝ ∞ (GaugeAmbientAlgebra.factorwiseNormalize (r := r) (s := s)) (GaugeAmbientAlgebra.unitaryThickening r s 1) := by
  intro a ha
  obtain ⟨h1, h2⟩ := forall_ne_zero_of_mem_unitaryThickening_one ha
  refine ContDiffAt.contDiffWithinAt ?_
  refine ContDiffAt.prodMk (contDiffAt_pi.2 fun i => ?_) (contDiffAt_pi.2 fun j => ?_)
  · have p : ContDiff ℝ ∞ (fun a : GaugeAmbientAlgebra r s => a.1 i) := (contDiff_apply ℝ ℍ i).comp contDiff_fst
    exact ContDiffAt.comp a (contDiffAt_inv_norm_smul (h1 i)) p.contDiffAt
  · have p : ContDiff ℝ ∞ (fun a : GaugeAmbientAlgebra r s => a.2 j) := (contDiff_apply ℝ ℂ j).comp contDiff_snd
    exact ContDiffAt.comp a (contDiffAt_inv_norm_smul (h2 j)) p.contDiffAt

theorem inv_norm_smul_mul_mul_of_norm_eq_one {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] {u v : K} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (a : K) : ‖u * a * v‖⁻¹ • (u * a * v) = u * (‖a‖⁻¹ • a) * v := by
  rw [norm_mul, norm_mul, hu, hv, one_mul, mul_one, mul_smul_comm, smul_mul_assoc]

theorem factorwiseNormalize_unitary_mul_mul {u v : GaugeAmbientAlgebra r s} (hu : u ∈ unitary (GaugeAmbientAlgebra r s)) (hv : v ∈ unitary (GaugeAmbientAlgebra r s))
    (a : GaugeAmbientAlgebra r s) : GaugeAmbientAlgebra.factorwiseNormalize (u * a * v) = u * GaugeAmbientAlgebra.factorwiseNormalize a * v := by
  obtain ⟨h1, h2⟩ := (mem_unitary_iff_norm_eq_one u).1 hu
  obtain ⟨h3, h4⟩ := (mem_unitary_iff_norm_eq_one v).1 hv
  exact Prod.ext (funext fun i => inv_norm_smul_mul_mul_of_norm_eq_one (h1 i) (h3 i) (a.1 i))
    (funext fun j => inv_norm_smul_mul_mul_of_norm_eq_one (h2 j) (h4 j) (a.2 j))

theorem exists_bound_iteratedFDeriv_factorwiseNormalize (k : ℕ) : ∃ C : ℝ, ∀ a ∈ GaugeAmbientAlgebra.unitaryThickening r s (1 / 2),
    ‖iteratedFDeriv ℝ k (GaugeAmbientAlgebra.factorwiseNormalize (r := r) (s := s)) a‖ ≤ C := by
  have : ProperSpace (GaugeAmbientAlgebra r s) := FiniteDimensional.proper ℝ _
  have hK : IsCompact (cthickening (1 / 2) (unitary (GaugeAmbientAlgebra r s) : Set (GaugeAmbientAlgebra r s))) :=
    isCompact_unitary.cthickening
  have hsub : cthickening (1 / 2) (unitary (GaugeAmbientAlgebra r s) : Set (GaugeAmbientAlgebra r s)) ⊆ GaugeAmbientAlgebra.unitaryThickening r s 1 := by
    rw [isCompact_unitary.cthickening_eq_biUnion_closedBall (by norm_num)]
    intro a ha
    simp only [mem_iUnion, mem_closedBall, dist_eq_norm] at ha
    obtain ⟨u, hu, h⟩ := ha
    exact ⟨u, hu, by linarith⟩
  have hc : ContinuousOn (iteratedFDeriv ℝ k (GaugeAmbientAlgebra.factorwiseNormalize (r := r) (s := s))) (GaugeAmbientAlgebra.unitaryThickening r s 1) :=
    (contDiffOn_factorwiseNormalize.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
      (isOpen_unitaryThickening 1).uniqueDiffOn).congr (iteratedFDerivWithin_of_isOpen k (isOpen_unitaryThickening 1)).symm
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hsub)
  refine ⟨C, fun a ha => hC a ?_⟩
  obtain ⟨u, hu, h⟩ := ha
  exact mem_cthickening_of_dist_le a u _ _ hu (by rw [dist_eq_norm]; exact h.le)

end FactorwiseNormalization
open FactorwiseNormalization

theorem factorwiseNormalize_isSmoothRetraction : FactorwiseNormalizeIsSmoothRetraction := fun _ _ =>
  ⟨isCompact_unitary,
    fun _ hu => ⟨norm_le_one_of_mem_unitary hu, factorwiseNormalize_eq_self_of_mem_unitary hu,
      fun a => ⟨norm_unitary_mul hu a, norm_mul_unitary hu a⟩⟩,
    isOpen_unitaryThickening, contDiffOn_factorwiseNormalize, fun _ ha => factorwiseNormalize_mem_unitary ha, fun _ hu _ hv a => factorwiseNormalize_unitary_mul_mul hu hv a, exists_bound_iteratedFDeriv_factorwiseNormalize⟩

instance instFactNormProperties : Fact FactorwiseNormalizeIsSmoothRetraction := ⟨factorwiseNormalize_isSmoothRetraction⟩

end MonopoleEquations
