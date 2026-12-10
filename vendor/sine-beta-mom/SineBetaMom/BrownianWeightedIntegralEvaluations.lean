module

public import SineBetaMom.BrownianWeightedIntegralClockBlocks

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace SineBetaMom

private theorem sum_fin_prefix_differences {n : ℕ} (x : Fin (n+1) → ℝ) (k : Fin (n+1)) :
    (∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j.val < k.val),
      (x j.succ - x j.castSucc)) = x k - x 0 := by
  classical
  let y (j : ℕ) : ℝ := if h : j < n+1 then x ⟨j,h⟩ else 0
  have hS : (∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j.val < k.val),
      (x j.succ - x j.castSucc)) = ∑ j ∈ Finset.range k.val, (y (j+1)-y j) := by
    apply Finset.sum_bij (fun j _ => j.val)
    · intro j hj
      simpa using hj
    · intro j _ i _ h
      exact Fin.ext h
    · intro j hj
      have hjk := Finset.mem_range.mp hj
      have hjn : j < n := by omega
      refine ⟨⟨j,hjn⟩, ?_, rfl⟩
      simp [hjk]
    · intro j _
      have hj := j.isLt
      simp only [y, dite_eq_left (show j.val+1 < n+1 by omega),
        dite_eq_left (show j.val < n+1 by omega)]
      have he₁ : j.succ = (⟨j.val+1, by omega⟩ : Fin (n+1)) := Fin.ext rfl
      have he₂ : j.castSucc = (⟨j.val, by omega⟩ : Fin (n+1)) := Fin.ext rfl
      rw [he₁, he₂]
  rw [hS, Finset.sum_range_sub]
  have he₁ : (⟨k.val,k.isLt⟩ : Fin (n+1)) = k := Fin.ext rfl
  have he₂ : (⟨0,Nat.zero_lt_succ n⟩ : Fin (n+1)) = 0 := Fin.ext rfl
  simp only [y, dite_eq_left k.isLt, dite_eq_left (Nat.zero_lt_succ n), he₁, he₂]

/-- A process starting at zero whose increments are limits of the prescribed
left sums has the time-changed Brownian finite-evaluation law. The ordered
evaluation array starts at zero and permits repeated times. The law retains
the full random weight environment as an observable. -/
theorem map_brownianUniformWeightedEvaluations_eq_clock {D : Type*} [MeasurableSpace D]
    {η : Measure D} [IsProbabilityMeasure η] {μ ν : Measure OneSidedRealPath}
    (hμ : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (hν : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) ν)
    {g : D × ℝ → ℝ} (hG : Measurable g) (hC : ∀ᵐ d ∂η, Continuous (fun u => g (d,u)))
    {X : ℝ≥0 → D × OneSidedRealPath → ℝ}
    (hX : ∀ u, Measurable (X u)) (h0 : ∀ᵐ p ∂η.prod μ, X 0 p = 0)
    (hI : ∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (η.prod μ)
      (fun n (p : D × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun u (q : OneSidedRealPath) => q u)
          (fun u => g (p.1,u)) (a : ℝ) (b : ℝ) n p.2)
      atTop (fun p => X b p - X a p))
    {n : ℕ} (t : Fin (n+1) → ℝ≥0) (ht : Monotone t) (ht0 : t 0 = 0) :
    (η.prod μ).map (fun p : D × OneSidedRealPath => (p.1, fun i => X (t i) p)) =
    (η.prod ν).map (fun p : D × OneSidedRealPath => (p.1, fun i =>
      p.2 (brownianWeightedClock (fun u => g (p.1,u)) (t i : ℝ)))) := by
  let : IsProbabilityMeasure ν := hν.isGaussianProcess.isProbabilityMeasure
  let a (j : Fin n) := (t j.castSucc : ℝ)
  let b (j : Fin n) := (t j.succ : ℝ)
  let A (u : ℝ≥0) (d : D) := brownianWeightedClock (fun v => g (d,v)) (u : ℝ)
  let Y (u : ℝ≥0) (p : D × OneSidedRealPath) := p.2 (A u p.1)
  let F (p : D × OneSidedRealPath) :=
    (p.1, fun j : Fin n => X (t j.succ) p - X (t j.castSucc) p)
  let G (p : D × OneSidedRealPath) :=
    (p.1, fun j : Fin n => Y (t j.succ) p - Y (t j.castSucc) p)
  have ha (j : Fin n) : 0 ≤ a j := NNReal.coe_nonneg _
  have hab (j : Fin n) : a j ≤ b j := (NNReal.coe_le_coe).mpr (ht (Fin.castSucc_le_succ j))
  have hD (j k : Fin n) (hjk : j ≠ k) : b j ≤ a k ∨ b k ≤ a j := by
    rcases lt_or_gt_of_ne hjk with h | h
    · exact Or.inl (NNReal.coe_le_coe.mpr (ht (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt h))))
    · exact Or.inr (NNReal.coe_le_coe.mpr (ht (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt h))))
  have hInc : (η.prod μ).map F = (η.prod ν).map G :=
    map_brownianUniformWeightedBlockClock_of_tendstoInMeasure hμ hν hG hC
      ha hab hD (fun j => hI _ _ (ht (Fin.castSucc_le_succ j)))
  let P (z : D × (Fin n → ℝ)) :=
    (z.1, fun i : Fin (n+1) => ∑ j ∈ (Finset.univ : Finset (Fin n)).filter
      (fun j => j.val < i.val), z.2 j)
  have hP : Measurable P := measurable_fst.prodMk (Measurable.of_eval fun i =>
    Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply j).comp measurable_snd)
  have hM : Measurable F := measurable_fst.prodMk (Measurable.of_eval fun j =>
    (hX (t j.succ)).sub (hX (t j.castSucc)))
  have hA (u : ℝ≥0) : Measurable (A u) := by
    unfold A brownianWeightedClock
    apply continuous_real_toNNReal.measurable.comp
    rw [show (fun d : D => ∫ v in 0..(u:ℝ), (g (d,v))^2) =
      (fun d : D => ∫ v in Ioc 0 (u:ℝ), (g (d,v))^2) from
        funext fun _ => intervalIntegral.integral_of_le (NNReal.coe_nonneg u)]
    exact ((hG.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ).restrict (Ioc 0 (u:ℝ)))).measurable
  have hE : Continuous (fun z : OneSidedRealPath × ℝ≥0 => z.1 z.2) := continuous_eval
  have hYM (u : ℝ≥0) : Measurable (Y u) :=
    hE.measurable.comp (measurable_snd.prodMk ((hA u).comp measurable_fst))
  have hN : Measurable G := measurable_fst.prodMk (Measurable.of_eval fun j =>
    (hYM (t j.succ)).sub (hYM (t j.castSucc)))
  have hY0 : ∀ᵐ p ∂η.prod ν, Y 0 p = 0 := by
    filter_upwards [(measurePreserving_snd (μ := η) (ν := ν)).quasiMeasurePreserving.ae
      hν.eval_zero_ae_eq_zero] with p hp
    simpa [Y, A, brownianWeightedClock] using hp
  have hXF : (fun p : D × OneSidedRealPath => (p.1, fun i => X (t i) p)) =ᵐ[η.prod μ] P ∘ F := by
    filter_upwards [h0] with p hp
    refine Prod.ext rfl (funext fun i => ?_)
    change X (t i) p = ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j.val < i.val),
      (X (t j.succ) p - X (t j.castSucc) p)
    simpa only [ht0,hp,sub_zero] using
      (sum_fin_prefix_differences (fun i => X (t i) p) i).symm
  have hYG : (fun p : D × OneSidedRealPath => (p.1, fun i => Y (t i) p)) =ᵐ[η.prod ν] P ∘ G := by
    filter_upwards [hY0] with p hp
    refine Prod.ext rfl (funext fun i => ?_)
    change Y (t i) p = ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j.val < i.val),
      (Y (t j.succ) p - Y (t j.castSucc) p)
    simpa only [ht0,hp,sub_zero] using
      (sum_fin_prefix_differences (fun i => Y (t i) p) i).symm
  change (η.prod μ).map (fun p : D × OneSidedRealPath => (p.1, fun i => X (t i) p)) =
    (η.prod ν).map (fun p : D × OneSidedRealPath => (p.1, fun i => Y (t i) p))
  rw [Measure.map_congr hXF, Measure.map_congr hYG, ← Measure.map_map hP hM,
    ← Measure.map_map hP hN, hInc]

end SineBetaMom

end
