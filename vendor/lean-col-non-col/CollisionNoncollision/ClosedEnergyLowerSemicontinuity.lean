module

public import CollisionNoncollision.CoreEnergyHilbert
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Maps.Proper.Basic

                                                                      
                                                                        
                                                 

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set Topology
open scoped ENNReal

noncomputable section

theorem isClosed_exists_graph_norm_le {H V : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (G : Submodule ℝ (H × V)) (hG : IsClosed (G : Set (H × V))) (R : ℝ) :
    IsClosed {u : H | ∃ v : V, (u, v) ∈ G ∧ ‖v‖ ≤ R} := by
  let B := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ V) R
  let : CompactSpace B := isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall (0 : StrongDual ℝ V) R)
  let e := InnerProductSpace.toDual ℝ V
  let W := toWeakSpace ℝ (H × V)
  let F (p : H × B) := W (p.1, e.symm (WeakDual.toStrongDual p.2.val))
  have hF : Continuous F := by
    apply WeakBilin.continuous_of_continuous_eval
    intro L
    change Continuous (fun p : H × B => L (p.1, e.symm (WeakDual.toStrongDual p.2.val)))
    let l := L.comp (ContinuousLinearMap.inl ℝ H V)
    let m := L.comp (ContinuousLinearMap.inr ℝ H V)
    let w := e.symm m
    have hEval : Continuous (fun p : H × B => p.2.val w) :=
      (WeakDual.eval_continuous w).comp (continuous_subtype_val.comp continuous_snd)
    apply ((l.continuous.comp continuous_fst).add hEval).congr
    intro p
    let v := e.symm (WeakDual.toStrongDual p.2.val)
    have hmv : m v = p.2.val w := by
      calc
        m v = inner ℝ w v := (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm
        _ = inner ℝ v w := real_inner_comm _ _
        _ = p.2.val w := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
    change l p.1 + p.2.val w = L (p.1, v)
    rw [← hmv]
    change L (p.1, 0) + L (0, v) = _
    rw [← map_add]
    simp
  have hWG : IsClosed (W '' (G : Set (H × V))) := by
    rw [← hG.closure_eq, G.convex.toWeakSpace_closure ℝ]
    exact isClosed_closure
  have hProj := isClosedMap_fst_of_compactSpace (F ⁻¹' (W '' (G : Set (H × V)))) (hWG.preimage hF)
  convert hProj using 1
  ext u
  constructor
  · rintro ⟨v, hv, hnorm⟩
    let phi : WeakDual ℝ V := (e v).toWeakDual
    have hphi : phi ∈ B := by
      change e v ∈ Metric.closedBall (0 : StrongDual ℝ V) R
      simpa only [Metric.mem_closedBall, dist_zero_right, e.norm_map] using hnorm
    refine ⟨(u, ⟨phi, hphi⟩), ⟨(u, v), hv, ?_⟩, rfl⟩
    change W (u, v) = W (u, e.symm (e v))
    rw [e.symm_apply_apply]
  · rintro ⟨⟨u, phi⟩, ⟨⟨u', v'⟩, hv', he⟩, rfl⟩
    have hPair : (u', v') = (u, e.symm (WeakDual.toStrongDual phi.val)) := W.injective he
    have hnorm : ‖WeakDual.toStrongDual phi.val‖ ≤ R := by
      have hphi := phi.property
      change WeakDual.toStrongDual phi.val ∈ Metric.closedBall 0 R at hphi
      simpa only [Metric.mem_closedBall, dist_zero_right] using hphi
    have hu : u' = u := congrArg Prod.fst hPair
    have hv : v' = e.symm (WeakDual.toStrongDual phi.val) := congrArg Prod.snd hPair
    refine ⟨v', ?_, ?_⟩
    · rwa [← hu]
    · rw [hv, e.symm.norm_map]
      exact hnorm

/-- A strong L² limit of uniformly energy-bounded functions admits a closed
energy witness with the same bound. -/
theorem HasClosedEnergy.of_tendsto_of_bound {μ : Law} {f : Configuration → ℝ}
    (hf : MemLp f 2 (μ : Measure Configuration)) (u : ℕ → Core μ)
    (hu : ApproximatesL2 μ u f) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hBound : ∀ n, preEnergy μ (u n).val ≤ C) :
    ∃ e ≤ C, HasClosedEnergy μ f e := by
  let R := Real.sqrt C.toReal
  let G := closedEnergyHilbertGraph μ
  let v := fun n => EnergyCore.ofCore (u n)
  have hG := isClosed_exists_graph_norm_le G (isClosed_closedEnergyHilbertGraph μ) R
  have hlim := (approximatesL2_iff_coreToL2_tendsto v hf).mp hu
  have hR2 : R ^ 2 = C.toReal := Real.sq_sqrt ENNReal.toReal_nonneg
  have hIn (n : ℕ) : coreToL2 μ (v n) ∈
      {k | ∃ w : EnergyHilbert μ, (k, w) ∈ G ∧ ‖w‖ ≤ R} := by
    refine ⟨coreToEnergyHilbert μ (v n), ?_, ?_⟩
    · exact (coreEnergyHilbertGraph μ).le_topologicalClosure ⟨v n, rfl⟩
    · have hn : preEnergy μ (v n).val ≤ C := hBound n
      rw [← ofReal_norm_coreToEnergyHilbert_sq μ (v n)] at hn
      have hh := ENNReal.toReal_mono hC hn
      rw [ENNReal.toReal_ofReal (sq_nonneg _), ← hR2] at hh
      exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Real.sqrt_nonneg _) hh
  obtain ⟨w, hw, hn⟩ := hG.mem_of_tendsto hlim (Eventually.of_forall hIn)
  refine ⟨ENNReal.ofReal (‖w‖ ^ 2), ?_,
    (hasClosedEnergy_iff_closedEnergyHilbertGraph hf).mpr ⟨w, hw, rfl⟩⟩
  rw [← ENNReal.ofReal_toReal hC, ← hR2]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hn 2)

end

end CollisionNoncollision

end
