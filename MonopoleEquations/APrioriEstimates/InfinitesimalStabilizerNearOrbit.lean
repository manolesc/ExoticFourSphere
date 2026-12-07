import MonopoleEquations.APrioriEstimates.PerturbationAndUnitaryGauge
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.NearOrbitStabilizer
open MonopoleEquations

theorem exp_smul_apply_eq_of_apply_eq_zero {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (T : V →L[ℝ] V) (w : V) (hw : T w = 0) (s : ℝ) : NormedSpace.exp (s • T) w = w := by
  let F : ℝ → V := fun t => NormedSpace.exp (t • T) w
  have hF : ∀ t, HasDerivAt F 0 t := by
    intro t
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) T t
    have h2 := ((ContinuousLinearMap.apply ℝ V w).hasFDerivAt).comp_hasDerivAt t h1
    refine h2.congr_deriv ?_
    simp [hw]
  have hc := is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt) (fun t => (hF t).deriv) s 0
  simpa [F] using hc

theorem eq_zero_of_forall_exp_smul_eq_one {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (T : V →L[ℝ] V) (h : ∀ s : ℝ, NormedSpace.exp (s • T) = 1) : T = 0 := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) T 0
  have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • T)) 0 0 := by
    have : (fun t : ℝ => NormedSpace.exp (t • T)) = fun _ => 1 := funext h
    rw [this]; exact hasDerivAt_const _ _
  have := h1.unique h2
  simpa using this

theorem infinitesimalAction_eq_zero_of_mem_slice [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (ht : OrbitTubularNeighborhood δ₀ n) {φ : RepresentationSpace}
    (hφ : φ ∈ normalSlice) (hφn : ‖φ‖ < δ₀) {η : InfinitesimalGaugeAlgebra 2 2} (h : bifundamentalDoubletFirstRep.infinitesimalAction η (firstRepBasePointAtOne + φ) = 0) : bifundamentalDoubletFirstRep.infinitesimalAction η = 0 := by
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  refine eq_zero_of_forall_exp_smul_eq_one _ fun s => ?_
  have hmem := exp_toGaugeAlgebra_mem_unitary (s • η)
  have hact : bifundamentalDoubletFirstRep.groupAction (NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra (s • η))) = NormedSpace.exp (s • bifundamentalDoubletFirstRep.infinitesimalAction η) := by
    rw [hV.groupAction_exp, map_smul]
  have hfix : bifundamentalDoubletFirstRep.groupAction (NormedSpace.exp (InfinitesimalGaugeAlgebra.toGaugeAlgebra (s • η))) (firstRepBasePointAtOne + φ) = firstRepBasePointAtOne + φ := by
    rw [hact]; exact exp_smul_apply_eq_of_apply_eq_zero _ _ h s
  have := (ht.eq_of_groupAction_seed_add_eq _ hmem φ hφ φ hφ hφn hφn hfix).2.1
  rw [← hact, this]

theorem eq_zero_of_infinitesimalAction_basePoint_eq_zero [Fact FirstRepBasePointOrbitMapBijective] {η : InfinitesimalGaugeAlgebra 2 2} (h : bifundamentalDoubletFirstRep.infinitesimalAction η firstRepBasePointAtOne = 0) : η = 0 := by
  have hb := ((Fact.out : FirstRepBasePointOrbitMapBijective) 1 (Or.inl rfl)).1
  have h0 : bifundamentalDoubletFirstRep.quaternionicOrbitMap (firstRepBasePoint 1) (fun _ => η) = bifundamentalDoubletFirstRep.quaternionicOrbitMap (firstRepBasePoint 1) 0 := by
    have h' : bifundamentalDoubletFirstRep.infinitesimalAction η (firstRepBasePoint 1) = 0 := h
    simp [QuaternionicRepresentation.quaternionicOrbitMap, h']
  have := congrFun (hb h0) 0
  simpa using this

theorem eq_zero_of_infinitesimalAction_eq_zero_of_dist_lt [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact FirstRepBasePointOrbitMapBijective] {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (ht : OrbitTubularNeighborhood δ₀ n) {v : RepresentationSpace}
    (hv : distSeedOrbit v < δ₀) {ξ : InfinitesimalGaugeAlgebra 2 2} (h : bifundamentalDoubletFirstRep.infinitesimalAction ξ v = 0) : ξ = 0 := by
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  obtain ⟨W, γ, -, hvW, -, hγ⟩ := ht.exists_smooth_local_slice_gauge v hv
  obtain ⟨hu, hsl, hn⟩ := hγ v hvW
  set u := γ v
  have e1 : firstRepBasePointAtOne + (bifundamentalDoubletFirstRep.groupAction u v - firstRepBasePointAtOne) = bifundamentalDoubletFirstRep.groupAction u v := by abel
  have h1 : bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.adjointAction u ξ) (firstRepBasePointAtOne + (bifundamentalDoubletFirstRep.groupAction u v - firstRepBasePointAtOne)) = 0 := by
    rw [e1]
    have := congrArg (fun T : RepresentationSpace →L[ℝ] RepresentationSpace => T v) (hV.groupAction_mul_infinitesimalAction hu ξ)
    simp only [ContinuousLinearMap.mul_apply] at this
    rw [← this, h, map_zero]
  have h2 := infinitesimalAction_eq_zero_of_mem_slice ht hsl hn h1
  have h3 : InfinitesimalGaugeAlgebra.adjointAction u ξ = 0 := eq_zero_of_infinitesimalAction_basePoint_eq_zero (by rw [h2]; rfl)
  have h4 := InfinitesimalGaugeAlgebra.norm_adjointAction_of_mem_unitary hu ξ
  rw [h3, norm_zero] at h4
  exact norm_eq_zero.1 h4.symm

theorem exists_sign_eq_of_act_eq_self [Fact BifundamentalDoubletFirstRepIsQuaternionicUnitary] [Fact BifundamentalDoubletFirstRepKernel] {δ₀ : ℝ} {n : RepresentationSpace → InfinitesimalGaugeAlgebra 2 2} (ht : OrbitTubularNeighborhood δ₀ n) {v : RepresentationSpace}
    (hv : distSeedOrbit v < δ₀) {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (h : bifundamentalDoubletFirstRep.groupAction g v = v) :
    ∃ e₁ e₂ : ℝ, IsSign e₁ ∧ IsSign e₂ ∧ g = centralElement ![e₁, e₂] ![e₁, e₁] := by
  have hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)
  obtain ⟨W, γ, -, hvW, -, hγ⟩ := ht.exists_smooth_local_slice_gauge v hv
  obtain ⟨hu, hsl, hn⟩ := hγ v hvW
  set u := γ v
  have e1 : firstRepBasePointAtOne + (bifundamentalDoubletFirstRep.groupAction u v - firstRepBasePointAtOne) = bifundamentalDoubletFirstRep.groupAction u v := by abel
  have hh : u * g * star u ∈ unitary (GaugeAmbientAlgebra 2 2) :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hu hg) (Unitary.star_mem hu)
  have hfix : bifundamentalDoubletFirstRep.groupAction (u * g * star u) (firstRepBasePointAtOne + (bifundamentalDoubletFirstRep.groupAction u v - firstRepBasePointAtOne)) = firstRepBasePointAtOne + (bifundamentalDoubletFirstRep.groupAction u v - firstRepBasePointAtOne) := by
    rw [e1, hV.groupAction_mul, hV.groupAction_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
      ← ContinuousLinearMap.mul_apply (bifundamentalDoubletFirstRep.groupAction (star u)), hV.groupAction_star_mul_self hu,
      ContinuousLinearMap.one_apply, h]
  obtain ⟨-, hact, -, hcen⟩ := ht.eq_of_groupAction_seed_add_eq _ hh _ hsl _ hsl hn hn hfix
  have hgh : g = u * g * star u := by
    calc g = star u * u * g * (star u * u) := by
          rw [Unitary.star_mul_self_of_mem hu]; simp
      _ = star u * (u * g * star u * u) := by simp [mul_assoc]
      _ = star u * (u * (u * g * star u)) := by rw [hcen u]
      _ = u * g * star u := by rw [← mul_assoc, Unitary.star_mul_self_of_mem hu, one_mul]
  have hg1 : bifundamentalDoubletFirstRep.groupAction g = 1 := by rw [hgh]; exact hact
  exact ((Fact.out : BifundamentalDoubletFirstRepKernel) g hg).1 hg1

end MonopoleEquations.NearOrbitStabilizer
