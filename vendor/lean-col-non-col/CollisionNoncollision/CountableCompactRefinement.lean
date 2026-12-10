module

public import CollisionNoncollision.CompactContainment

/-! A common compact form nest for countably many quasi-continuous
observables, with a prescribed capacity-zero set removed. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

noncomputable section

theorem exists_common_form_nest_refinement {μ : Law} (hcl : Closable μ)
    (G : ℕ → ℕ → Set Configuration) (hG : ∀ i, IsNest μ (G i)) :
    ∃ F : ℕ → Set Configuration, IsNest μ F ∧
      ∀ n i, ∃ k, F n ⊆ G i k := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let b (n i : ℕ) : ℝ := (r n / 2) * (1 / 2 : ℝ) ^ i
  have hb (n i : ℕ) : 0 < b n i := by dsimp [b, r]; positivity
  have hSummable (n : ℕ) : Summable (b n) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left (r n / 2)
  have hSum (n : ℕ) : (∑' i, b n i) = r n := by
    simp only [b, tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
    ring
  have hsmall (n i : ℕ) : ∃ k, openCapacity μ (G i k)ᶜ < ENNReal.ofReal (b n i ^ 2) :=
    ((hG i).compl_openCapacity_tendsto_zero.eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hb n i))))).exists
  choose k hk using hsmall
  let l (n i : ℕ) := (Finset.range (n + 1)).sup (fun j => k j i)
  have hkl (n i : ℕ) : k n i ≤ l n i :=
    Finset.le_sup (f := fun j => k j i) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hl (i : ℕ) : Monotone fun n => l n i := by
    intro n m hnm
    exact Finset.sup_mono (Finset.range_subset_range.mpr (Nat.succ_le_succ hnm))
  let F (n : ℕ) := ⋂ i, G i (l n i)
  have hClosed (n : ℕ) : IsClosed (F n) := isClosed_iInter fun i => (hG i).2.1 (l n i)
  have hMonotone : Monotone F := fun _ _ hnm => iInter_mono fun i => (hG i).1 (hl i hnm)
  have hF (n i : ℕ) : F n ⊆ G i (l n i) := iInter_subset _ i
  have hOpenMono : Monotone (openCapacity μ) := by
    intro A B hAB
    unfold openCapacity
    refine le_iInf fun f => le_iInf fun hf => ?_
    exact iInf_le_of_le f (iInf_le_of_le ⟨hf.1, ae_restrict_of_ae_restrict_of_subset hAB hf.2⟩ le_rfl)
  have hcost (n i : ℕ) :
      openCapacity μ (G i (l n i))ᶜ ≤ ENNReal.ofReal (b n i ^ 2) :=
    (hOpenMono (compl_subset_compl.mpr ((hG i).1 (hkl n i)))).trans (hk n i).le
  choose e heM heD heQ he01 heOn heCost using fun n i =>
    exists_borel_quasiContinuous_unit_equilibrium hcl (G i (l n i))ᶜ
  have hSeries (n : ℕ) : ∃ v : Configuration → ℝ, ClosedDomain μ v ∧
      (∀ θ, v θ ∈ Icc (0 : ℝ) 1) ∧
      (∀ᵐ θ ∂(μ : Measure Configuration), θ ∉ F n → v θ = 1) ∧
      formNormSq μ v ≤ 2 * ENNReal.ofReal (r n ^ 2) := by
    obtain ⟨v, _, hvD, hvC, hvge⟩ := exists_nonnegative_closed_series hcl (e n) (heD n)
      (fun i θ => (he01 n i θ).1) (b n) (fun i => (hb n i).le) (hSummable n)
      (fun i => (heCost n i).le.trans (hcost n i))
    refine ⟨unitClip ∘ v, hvD.unitClip, fun θ => ⟨unitClip_nonneg _, unitClip_le_one _⟩, ?_, ?_⟩
    · have hEq : ∀ᵐ θ ∂(μ : Measure Configuration), ∀ i, θ ∉ G i (l n i) → e n i θ = 1 :=
        ae_all_iff.mpr fun i => (ae_restrict_iff' ((hG i).2.1 (l n i)).isOpen_compl.measurableSet).mp (heOn n i)
      filter_upwards [hvge, hEq] with θ hθge hθEq hθ
      obtain ⟨i, hi⟩ : ∃ i, θ ∉ G i (l n i) := by simpa [F] using hθ
      exact unitClip_of_one_le (hθEq i hi ▸ hθge i)
    · exact (formNormSq_unitClip_le hcl hvD).trans (by rwa [hSum] at hvC)
  choose v hvD hv01 hvOn hvCost using hSeries
  have hLim : Tendsto (fun n => 2 * ENNReal.ofReal (r n ^ 2)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞))
      (ENNReal.tendsto_ofReal ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow (2 : ℕ)))
      (Or.inr (by norm_num))
    simpa only [r, zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero, mul_zero] using h
  have hVC : Tendsto (fun n => formNormSq μ (v n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim (fun _ => bot_le) hvCost
  exact ⟨F, isNest_of_unit_form_tests hcl hMonotone hClosed v hvD hv01 hvOn hVC,
    fun n i => ⟨l n i, hF n i⟩⟩

theorem exists_compact_nest_for_countably_quasiContinuous {μ : Law} (hcl : Closable μ)
    (g : ℕ → Configuration → ℝ) (hg : ∀ n, QuasiContinuous μ (g n))
    {A : Set Configuration} (hA : capacity μ A = 0) :
    ∃ F : ℕ → Set Configuration, IsNest μ F ∧ (∀ n, IsCompact (F n)) ∧
      (∀ n, Disjoint (F n) A) ∧ ∀ n i, ContinuousOn (g i) (F n) := by
  obtain ⟨K, hK, hKc⟩ := exists_compact_nest_of_closable hcl
  obtain ⟨B, hB, hBA⟩ := formExceptional_of_capacity_eq_zero hcl hA
  choose G hG hGg using hg
  let H : ℕ → ℕ → Set Configuration := Nat.rec (fun n => K n ∩ B n) (fun n _ => G n)
  have hH : ∀ i, IsNest μ (H i) := by
    intro i
    cases i with
    | zero => exact hK.inter hcl hB
    | succ i => exact hG i
  obtain ⟨F, hF, hRef⟩ := exists_common_form_nest_refinement hcl H hH
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨j, hj⟩ := hRef n 0
    exact (hKc j).of_isClosed_subset (hF.2.1 n) (hj.trans inter_subset_left)
  · intro n
    obtain ⟨j, hj⟩ := hRef n 0
    apply disjoint_left.mpr
    intro θ hθF hθA
    exact hBA hθA (mem_iUnion.mpr ⟨j, (hj hθF).2⟩)
  · intro n i
    obtain ⟨j, hj⟩ := hRef n (i + 1)
    exact (hGg i j).mono hj

end

end CollisionNoncollision

end
