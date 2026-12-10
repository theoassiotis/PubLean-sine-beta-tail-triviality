module

public import SineBetaMom.Processes
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Cylinders

public section

open MeasureTheory ProbabilityTheory Set

namespace SineBetaMom

private theorem measurable_noiseIncrement {P : PhaseModel} (hP : IsBrownianNoise P) (a b : ℝ) :
    Measurable (noiseIncrement P a b) :=
  (hP.1 b).sub (hP.1 a)

theorem measurable_noiseIncrement_past (P : PhaseModel) {a b t : ℝ}
    (hab : a ≤ b) (hbt : b ≤ t) :
    @Measurable P.Sample (ℝ × ℝ) (noisePast P t) inferInstance (noiseIncrement P a b) := by
  apply Measurable.of_comap_le
  unfold noisePast
  refine le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hab ?_))
  exact le_iSup (fun _ : b ≤ t => MeasurableSpace.comap (noiseIncrement P a b) inferInstance) hbt

private def incrementsOnGrid (P : PhaseModel) (τ : ℕ → ℝ) (n : ℕ)
    (ω : P.Sample) (i : Fin n) : ℝ × ℝ :=
  noiseIncrement P (τ i.val) (τ (i.val + 1)) ω

private theorem measurable_incrementsOnGrid {P : PhaseModel} (hP : IsBrownianNoise P)
    (τ : ℕ → ℝ) (n : ℕ) : Measurable (incrementsOnGrid P τ n) :=
  Measurable.of_eval fun _ => measurable_noiseIncrement hP _ _

private theorem law_incrementsOnGrid_succ {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hP : IsBrownianNoise P)
    {τ : ℕ → ℝ} (hτ : Monotone τ) (n : ℕ) :
    P.law.map (incrementsOnGrid P τ (n + 1)) =
      ((P.law.map (incrementsOnGrid P τ n)).prod
        ((gaussianReal 0 (Real.toNNReal (τ (n + 1) - τ n))).prod
          (gaussianReal 0 (Real.toNNReal (τ (n + 1) - τ n))))).map
        (fun p : (Fin n → ℝ × ℝ) × (ℝ × ℝ) => Fin.snoc p.1 p.2) := by
  let X := incrementsOnGrid P τ n
  let Y := noiseIncrement P (τ n) (τ (n + 1))
  let G := gaussianReal 0 (Real.toNNReal (τ (n + 1) - τ n))
  have hX : Measurable X := measurable_incrementsOnGrid hP τ n
  have hY : Measurable Y := measurable_noiseIncrement hP _ _
  have hPast : @Measurable P.Sample (Fin n → ℝ × ℝ) (noisePast P (τ n)) inferInstance X := by
    apply @Measurable.of_eval P.Sample (Fin n) (fun _ => ℝ × ℝ) (noisePast P (τ n)) _ X
    intro i
    exact measurable_noiseIncrement_past P
      (hτ (Nat.le_succ i.val)) (hτ (Nat.succ_le_of_lt i.isLt))
  obtain ⟨hYL, hIndep⟩ := hP.2.2 (τ n) (τ (n + 1)) (hτ (Nat.le_succ n))
  have hIndepFun : IndepFun X Y P.law := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hIndep hPast.comap_le
  have hLaw := hIndepFun.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  let F (p : (Fin n → ℝ × ℝ) × (ℝ × ℝ)) : Fin (n + 1) → ℝ × ℝ := Fin.snoc p.1 p.2
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [F, Fin.snoc_last] using
        (measurable_snd : Measurable (fun p : (Fin n → ℝ × ℝ) × (ℝ × ℝ) => p.2))
    · simpa only [F, Fin.snoc_castSucc, Function.comp_def] using
        ((measurable_pi_apply j).comp measurable_fst :
          Measurable (fun p : (Fin n → ℝ × ℝ) × (ℝ × ℝ) => p.1 j))
  have hEq : F ∘ (fun ω => (X ω, Y ω)) = incrementsOnGrid P τ (n + 1) := by
    funext ω i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [F, Function.comp_apply, incrementsOnGrid, Y]
    · simp [F, Function.comp_apply, incrementsOnGrid, X]
  change P.law.map (incrementsOnGrid P τ (n + 1)) = ((P.law.map X).prod (G.prod G)).map F
  rw [← hEq, ← Measure.map_map hF (hX.prodMk hY), hLaw, hYL]

private theorem law_incrementsOnGrid_eq {P S : PhaseModel}
    [IsProbabilityMeasure P.law] [IsProbabilityMeasure S.law]
    (hP : IsBrownianNoise P) (hS : IsBrownianNoise S) {τ : ℕ → ℝ} (hτ : Monotone τ) :
    ∀ n, P.law.map (incrementsOnGrid P τ n) = S.law.map (incrementsOnGrid S τ n) := by
  intro n
  induction n with
  | zero =>
      have hP' : incrementsOnGrid P τ 0 = fun _ => (0 : Fin 0 → ℝ × ℝ) := by
        funext ω i
        exact Fin.elim0 i
      have hS' : incrementsOnGrid S τ 0 = fun _ => (0 : Fin 0 → ℝ × ℝ) := by
        funext ω i
        exact Fin.elim0 i
      rw [hP', hS', Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  | succ n ih =>
      rw [law_incrementsOnGrid_succ hP hτ, law_incrementsOnGrid_succ hS hτ, ih]

private def incrementPrefix {n : ℕ} (v : Fin n → ℝ × ℝ) (j : ℕ) : ℝ × ℝ :=
  ∑ i ∈ Finset.range j, if h : i < n then v ⟨i, h⟩ else 0

private theorem measurable_incrementPrefix (n j : ℕ) :
    Measurable (fun v : Fin n → ℝ × ℝ => incrementPrefix v j) := by
  apply Finset.measurable_sum
  intro i _
  by_cases h : i < n
  · simpa only [dite_eq_left h] using
      (measurable_pi_apply (⟨i, h⟩ : Fin n) : Measurable (fun v : Fin n → ℝ × ℝ => v ⟨i, h⟩))
  · simpa only [dite_eq_right h] using
      (measurable_const : Measurable (fun _ : Fin n → ℝ × ℝ => (0 : ℝ × ℝ)))

private theorem incrementPrefix_incrementsOnGrid (P : PhaseModel) (τ : ℕ → ℝ)
    (ω : P.Sample) {n j : ℕ} (hj : j ≤ n) :
    incrementPrefix (incrementsOnGrid P τ n ω) j = P.noise (τ j) ω - P.noise (τ 0) ω := by
  rw [← Finset.sum_range_sub (fun k => P.noise (τ k) ω) j]
  apply Finset.sum_congr rfl
  intro i hi
  rw [dite_eq_left ((Finset.mem_range.mp hi).trans_le hj)]
  rfl

/-- The Brownian-noise contract determines every finite joint law, for
arbitrary real sampling times including repeated and negative times. -/
theorem brownianNoise_finiteLaw_eq {P S : PhaseModel}
    [IsProbabilityMeasure P.law] [IsProbabilityMeasure S.law]
    (hP : IsBrownianNoise P) (hS : IsBrownianNoise S) {m : ℕ} (t : Fin m → ℝ) :
    P.law.map (fun ω i => P.noise (t i) ω) =
      S.law.map (fun ω i => S.noise (t i) ω) := by
  let u : Fin (m + 1) → ℝ := Fin.cons (0 : ℝ) t
  let σ := Tuple.sort u
  let τ (k : ℕ) := u (σ ⟨min k m, Nat.lt_succ_of_le (min_le_right k m)⟩)
  have hτ : Monotone τ := by
    intro a b hab
    exact Tuple.monotone_sort u (show (⟨min a m, _⟩ : Fin (m + 1)) ≤ ⟨min b m, _⟩
      from min_le_min_right m hab)
  let r (i : Fin (m + 1)) := (σ.symm i : ℕ)
  have hr (i : Fin (m + 1)) : r i ≤ m := Nat.le_of_lt_succ (σ.symm i).isLt
  have hTimes (i : Fin (m + 1)) : τ (r i) = u i := by
    have hIdx : (⟨min (r i) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (m + 1)) =
        σ.symm i := Fin.ext (min_eq_left (hr i))
    change u (σ ⟨min (r i) m, _⟩) = u i
    rw [hIdx, Equiv.apply_symm_apply]
  let F (v : Fin m → ℝ × ℝ) (i : Fin m) :=
    incrementPrefix v (r i.succ) - incrementPrefix v (r 0)
  have hF : Measurable F := Measurable.of_eval fun i =>
    (measurable_incrementPrefix m (r i.succ)).sub (measurable_incrementPrefix m (r 0))
  have hRecover {Q : PhaseModel} (hQ : IsBrownianNoise Q) :
      F ∘ incrementsOnGrid Q τ m =ᵐ[Q.law] fun ω i => Q.noise (t i) ω := by
    filter_upwards [hQ.2.1] with ω hω
    funext i
    change incrementPrefix (incrementsOnGrid Q τ m ω) (r i.succ) -
      incrementPrefix (incrementsOnGrid Q τ m ω) (r 0) = Q.noise (t i) ω
    rw [incrementPrefix_incrementsOnGrid Q τ ω (hr i.succ),
      incrementPrefix_incrementsOnGrid Q τ ω (hr 0), hTimes, hTimes]
    simp [u, hω.2]
  rw [← Measure.map_congr (hRecover hP), ← Measure.map_congr (hRecover hS),
    ← Measure.map_map hF (measurable_incrementsOnGrid hP τ m),
    ← Measure.map_map hF (measurable_incrementsOnGrid hS τ m),
    law_incrementsOnGrid_eq hP hS hτ]

/-- The complete Brownian coordinate array has the same product-measurable
law in every probability realization of the noise contract. -/
theorem brownianNoise_arrayLaw_eq {P S : PhaseModel}
    [IsProbabilityMeasure P.law] [IsProbabilityMeasure S.law]
    (hP : IsBrownianNoise P) (hS : IsBrownianNoise S) {ι : Type*} (t : ι → ℝ) :
    P.law.map (fun ω i => P.noise (t i) ω) = S.law.map (fun ω i => S.noise (t i) ω) := by
  let X (ω : P.Sample) (i : ι) := P.noise (t i) ω
  let Y (η : S.Sample) (i : ι) := S.noise (t i) η
  have hX : Measurable X := Measurable.of_eval fun i => hP.1 (t i)
  have hY : Measurable Y := Measurable.of_eval fun i => hS.1 (t i)
  have : IsProbabilityMeasure (P.law.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (S.law.map Y) := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  change P.law.map X = S.law.map Y
  refine ext_of_generate_finite (measurableCylinders (fun _ : ι => ℝ × ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
  · intro B hB
    obtain ⟨s, T, hT, rfl⟩ := (mem_measurableCylinders B).mp hB
    let πs (v : ι → ℝ × ℝ) (i : s) := v i.val
    have hπs : Measurable πs := Measurable.of_eval fun i => measurable_pi_apply i.val
    let e := s.equivFin.symm
    let g (v : Fin s.card → ℝ × ℝ) (i : s) := v (s.equivFin i)
    have hg : Measurable g := Measurable.of_eval fun i => measurable_pi_apply (s.equivFin i)
    let X' (ω : P.Sample) (j : Fin s.card) := P.noise (t (e j)) ω
    let Y' (η : S.Sample) (j : Fin s.card) := S.noise (t (e j)) η
    have hX' : Measurable X' := Measurable.of_eval fun j => hP.1 (t (e j))
    have hY' : Measurable Y' := Measurable.of_eval fun j => hS.1 (t (e j))
    have hL : P.law.map X' = S.law.map Y' := brownianNoise_finiteLaw_eq hP hS (fun j => t (e j))
    have hPush := congrArg (Measure.map g) hL
    rw [Measure.map_map hg hX', Measure.map_map hg hY'] at hPush
    have hR₁ : g ∘ X' = πs ∘ X := by funext ω i; simp [g, X', πs, X, e]
    have hR₂ : g ∘ Y' = πs ∘ Y := by funext η i; simp [g, Y', πs, Y, e]
    rw [hR₁, hR₂, ← Measure.map_map hπs hX, ← Measure.map_map hπs hY] at hPush
    change P.law.map X (πs ⁻¹' T) = S.law.map Y (πs ⁻¹' T)
    rw [← Measure.map_apply hπs hT, ← Measure.map_apply hπs hT, hPush]
  · rw [measure_univ, measure_univ]

end SineBetaMom

end
