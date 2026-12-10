module

public import SineBetaMom.ReversedCanonicalEntrance
public import SineBetaMom.ReversedCanonicalNonvanishing
public import SineBetaMom.CanonicalPhaseTerminal

@[expose] public section

open Filter Matrix MeasureTheory Set unitInterval
open scoped Interval Matrix Topology

namespace SineBetaMom

/-- The normalized real canonical solution on the closed physical interval. -/
noncomputable def reversedDiracGlobalSolution {P : DiracPath} {a : ℝ} (ha : 0 ≤ a)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1)
    (z t : ℝ) : Fin 2 → ℝ :=
  reversedDiracUnscale a zero_le_one (reversedDiracWeightedGlobalSolution ha zero_le_one hA z) t

@[simp] theorem reversedDiracGlobalSolution_zero_time {P : DiracPath} {a : ℝ} (ha : 0 ≤ a)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1) (z : ℝ) :
    reversedDiracGlobalSolution ha hA z 0 = diracLeftBoundary :=
  (reversedDiracGlobalSolution_spec ha zero_le_one hA z).1

theorem continuous_reversedDiracGlobalSolution_joint {P : DiracPath} {a : ℝ} (ha : 0 ≤ a)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1) :
    Continuous (fun p : ℝ × I => reversedDiracGlobalSolution ha hA p.1 p.2) := by
  let G := reversedDiracWeightedGlobalSolution ha zero_le_one hA
  let U (p : ℝ × I) := G p.1 p.2
  have hG := continuous_reversedDiracWeightedGlobalSolution ha zero_le_one hA
  have hU : Continuous U := continuous_eval.comp ((hG.comp continuous_fst).prodMk continuous_snd)
  have hPow : Continuous (fun p : ℝ × I => (p.2:ℝ)^a) :=
    (Real.continuous_rpow_const ha).comp (continuous_subtype_val.comp continuous_snd)
  apply continuous_pi
  intro i
  have hAt (p : ℝ × I) : reversedDiracGlobalSolution ha hA p.1 p.2 =
      ![(U p).1,(p.2:ℝ)^a*(U p).2] := by
    unfold reversedDiracGlobalSolution reversedDiracUnscale
    rw [reversedCanonicalExtend_of_mem zero_le_one _ p.2.2]
  simp_rw [hAt]
  fin_cases i
  · exact hU.fst
  · exact hPow.mul hU.snd

private theorem continuous_reversedDiracFrame_correction {P : DiracPath} {a η C : ℝ}
    (ha : 0 ≤ a) (hC : 0 < C) (hη : 0 ≤ η) (hη₃ : 3*η < 1)
    (hLower : ∀ t ∈ Ioc (0:ℝ) 1, C⁻¹*t^(-a+η) ≤ P.y t)
    (hX : ∀ t ∈ Ioc (0:ℝ) 1, |P.x t| ≤ C*t^(-a-η))
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1)
    (v : ℝ → ℝ) (hCv : ContinuousOn v (Ioc (0:ℝ) 1))
    (hV : ∀ t ∈ Ioc (0:ℝ) 1, |v t| ≤ C*t^(-a-η)) :
    Continuous (fun p : ℝ × I => v p.2 * reversedDiracGlobalSolution ha hA p.1 p.2 1) := by
  let G := reversedDiracWeightedGlobalSolution ha zero_le_one hA
  let H := reversedDiracGlobalSolution ha hA
  let U (p : ℝ × I) := v p.2 * H p.1 p.2 1
  have hG : Continuous G := continuous_reversedDiracWeightedGlobalSolution ha zero_le_one hA
  have hH : Continuous (fun p : ℝ × I => H p.1 p.2 1) :=
    (continuous_apply 1).comp (continuous_reversedDiracGlobalSolution_joint ha hA)
  have hZero (p : ℝ × I) (ht : (p.2:ℝ) = 0) : U p = 0 := by
    change v (p.2:ℝ) * (reversedDiracGlobalSolution ha hA p.1 p.2 1) = 0
    rw [ht,reversedDiracGlobalSolution_zero_time]
    simp [diracLeftBoundary]
  apply continuous_iff_continuousAt.mpr
  intro p
  rcases eq_or_lt_of_le (unitInterval.nonneg p.2) with he | hp
  · have hpZ : (p.2:ℝ) = 0 := he.symm
    change Tendsto U (𝓝 p) (𝓝 (U p))
    rw [hZero p hpZ]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    let D (z : ℝ) := |z| * ((C+C^2)/2*‖G z‖)/(a-2*η+1)
    have hpD : 0 < a-2*η+1 := by linarith
    have hD : Continuous D :=
      (continuous_abs.mul ((hG.norm).const_mul ((C+C^2)/2))).div_const _
    let b (q : ℝ × I) := (C*D q.1)*(q.2:ℝ)^(1-3*η)
    have hbC : Continuous b := ((hD.comp continuous_fst).const_mul C).mul
      ((Real.continuous_rpow_const (sub_pos.mpr hη₃).le).comp (continuous_subtype_val.comp continuous_snd))
    have hb₀ : b p = 0 := by
      dsimp [b]
      rw [hpZ,Real.zero_rpow (sub_pos.mpr hη₃).ne',mul_zero]
    have hbLim := hbC.tendsto p
    rw [hb₀] at hbLim
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun q => ?_) hbLim
    rcases eq_or_lt_of_le (unitInterval.nonneg q.2) with hq | hq
    · rw [hZero q hq.symm,norm_zero]
      dsimp [b,D]
      positivity [Real.rpow_nonneg (unitInterval.nonneg q.2) (1-3*η)]
    · have hqt : (q.2:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨hq,unitInterval.le_one q.2⟩
      have h₂ := abs_reversedDiracUnscale_second_le ha hC hη hη₃ hLower hX hA q.1
          (reversedDiracWeightedGlobalSolution_eq ha zero_le_one hA q.1) hqt
      simp only [U, Real.norm_eq_abs, abs_mul]
      calc
        _ ≤ (C*(q.2:ℝ)^(-a-η))*(D q.1*(q.2:ℝ)^(a-2*η+1)) :=
            mul_le_mul (hV _ hqt) h₂ (abs_nonneg _) (by positivity)
        _ = b q := by
          dsimp only [b]
          rw [show 1-3*η = (-a-η)+(a-2*η+1) by ring,Real.rpow_add hq (-a-η) (a-2*η+1)]
          ring
  · let A : Set I := {u | 0 < (u:ℝ)}
    have hO : IsOpen A := isOpen_lt continuous_const continuous_subtype_val
    have hV' : ContinuousOn (fun t : I => v t) A := hCv.comp continuous_subtype_val.continuousOn
      (fun t ht => ⟨ht,unitInterval.le_one t⟩)
    have hVa : ContinuousAt (fun t : I => v t) p.2 := (hV' p.2 hp).continuousAt (hO.mem_nhds hp)
    exact (hVa.comp continuous_snd.continuousAt).mul hH.continuousAt

/-- The source moving-frame vector is jointly continuous in spectral
parameter and physical time, including the singular entrance. -/
theorem continuous_reversedCanonicalGlobalFrame {P : DiracPath} {a η C : ℝ}
    (ha : 0 ≤ a) (hC : 0 < C) (hη : 0 ≤ η) (hη₃ : 3*η < 1)
    (hx : ContinuousOn P.x (Ioc (0:ℝ) 1)) (hy : ContinuousOn P.y (Ioc (0:ℝ) 1))
    (hLower : ∀ t ∈ Ioc (0:ℝ) 1, C⁻¹*t^(-a+η) ≤ P.y t)
    (hUpper : ∀ t ∈ Ioc (0:ℝ) 1, P.y t ≤ C*t^(-a-η))
    (hX : ∀ t ∈ Ioc (0:ℝ) 1, |P.x t| ≤ C*t^(-a-η))
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1) :
    Continuous (fun p : ℝ × I =>
      reversedCanonicalFrameVector P (reversedDiracGlobalSolution ha hA p.1) p.2) := by
  have hA₀ : Continuous (fun p : ℝ × I => reversedDiracGlobalSolution ha hA p.1 p.2 0) :=
    (continuous_apply 0).comp (continuous_reversedDiracGlobalSolution_joint ha hA)
  have hx := continuous_reversedDiracFrame_correction ha hC hη hη₃ hLower hX hA P.x hx hX
  have hy := continuous_reversedDiracFrame_correction ha hC hη hη₃ hLower hX hA P.y hy (fun t ht => by
    have hP : 0 < P.y t := (mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos ht.1 _)).trans_le (hLower t ht)
    rw [abs_of_pos hP]
    exact hUpper t ht)
  exact (hA₀.sub hx).prodMk hy

@[simp] theorem reversedCanonicalGlobalFrame_zero {P : DiracPath} {a : ℝ} (ha : 0 ≤ a)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1) (z : ℝ) :
    reversedCanonicalFrameVector P (reversedDiracGlobalSolution ha hA z) 0 = (1,0) := by
  unfold reversedCanonicalFrameVector
  rw [reversedDiracGlobalSolution_zero_time]
  simp [diracLeftBoundary]

theorem reversedCanonicalGlobalFrame_ne_zero {P : DiracPath} {a : ℝ} (ha : 0 ≤ a)
    (hx : ContinuousOn P.x (Ioc (0:ℝ) 1)) (hy : ContinuousOn P.y (Ioc (0:ℝ) 1))
    (hPos : ∀ t ∈ Ioc (0:ℝ) 1, 0 < P.y t)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1) (z : ℝ) (t : I) :
    reversedCanonicalFrameVector P (reversedDiracGlobalSolution ha hA z) t ≠ 0 := by
  rcases eq_or_lt_of_le (unitInterval.nonneg t) with h | h
  · rw [← h,reversedCanonicalGlobalFrame_zero]
    intro hbad
    have h1 := congrArg Prod.fst hbad
    norm_num at h1
  have ht : (t:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨h,unitInterval.le_one t⟩
  have hN := reversedDiracUnscale_ne_zero ha hx hy hPos hA z
    (reversedDiracWeightedGlobalSolution_eq ha zero_le_one hA z) ht
  let H := reversedDiracGlobalSolution ha hA z
  intro hBad
  change (H t 0-P.x t*H t 1,P.y t*H t 1) = (0,0) at hBad
  have h₂ : H t 1 = 0 := (mul_eq_zero.mp (congrArg Prod.snd hBad)).resolve_left (hPos t ht).ne'
  have h₀ : H t 0 = 0 := by
    have hL := congrArg Prod.fst hBad
    simpa only [h₂,mul_zero,sub_zero] using hL
  apply hN
  change H t = 0
  funext i
  fin_cases i
  · exact h₀
  · exact h₂

/-- The source phase lift built directly from the deterministic canonical
solution. It is continuous at all spectral parameters and all physical
times and has the normalized entrance simultaneously in the spectrum. -/
noncomputable def reversedCanonicalGlobalPhase {P : DiracPath} {a η C : ℝ}
    (ha : 0 ≤ a) (hC : 0 < C) (hη : 0 ≤ η) (hη₃ : 3*η < 1)
    (hx : ContinuousOn P.x (Ioc (0:ℝ) 1)) (hy : ContinuousOn P.y (Ioc (0:ℝ) 1))
    (hLower : ∀ t ∈ Ioc (0:ℝ) 1, C⁻¹*t^(-a+η) ≤ P.y t)
    (hUpper : ∀ t ∈ Ioc (0:ℝ) 1, P.y t ≤ C*t^(-a-η))
    (hX : ∀ t ∈ Ioc (0:ℝ) 1, |P.x t| ≤ C*t^(-a-η))
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1) : C(ℝ × I, ℝ) :=
  canonicalVectorPhaseLift
    ⟨fun p => reversedCanonicalFrameVector P (reversedDiracGlobalSolution ha hA p.1) p.2,
      continuous_reversedCanonicalGlobalFrame ha hC hη hη₃ hx hy hLower hUpper hX hA⟩
    (fun p => reversedCanonicalGlobalFrame_ne_zero ha hx hy
      (fun t ht => (mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos ht.1 _)).trans_le (hLower t ht))
      hA p.1 p.2)
    (fun z => by
      change 0 < (reversedCanonicalFrameVector P (reversedDiracGlobalSolution ha hA z) 0).1
      rw [reversedCanonicalGlobalFrame_zero]
      norm_num)
    (fun z => by
      change (reversedCanonicalFrameVector P (reversedDiracGlobalSolution ha hA z) 0).2 = 0
      rw [reversedCanonicalGlobalFrame_zero])

@[simp] theorem reversedCanonicalGlobalPhase_zero_time {P : DiracPath} {a η C : ℝ}
    (ha : 0 ≤ a) (hC : 0 < C) (hη : 0 ≤ η) (hη₃ : 3*η < 1)
    (hx : ContinuousOn P.x (Ioc (0:ℝ) 1)) (hy : ContinuousOn P.y (Ioc (0:ℝ) 1))
    (hLower : ∀ t ∈ Ioc (0:ℝ) 1, C⁻¹*t^(-a+η) ≤ P.y t)
    (hUpper : ∀ t ∈ Ioc (0:ℝ) 1, P.y t ≤ C*t^(-a-η))
    (hX : ∀ t ∈ Ioc (0:ℝ) 1, |P.x t| ≤ C*t^(-a-η))
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1) (z : ℝ) :
    reversedCanonicalGlobalPhase ha hC hη hη₃ hx hy hLower hUpper hX hA (z,0) = 0 :=
  canonicalVectorPhaseLift_zero _ _ _ _ _

/-- The normalized terminal spectral phase hits the independently chosen
right boundary exactly when the canonical endpoint pairing vanishes. -/
theorem reversedCanonicalGlobalPhase_terminal_zero_iff {P : DiracPath} {a η C : ℝ}
    (ha : 0 ≤ a) (hC : 0 < C) (hη : 0 ≤ η) (hη₃ : 3*η < 1)
    (hx : ContinuousOn P.x (Ioc (0:ℝ) 1)) (hy : ContinuousOn P.y (Ioc (0:ℝ) 1))
    (hLower : ∀ t ∈ Ioc (0:ℝ) 1, C⁻¹*t^(-a+η) ≤ P.y t)
    (hUpper : ∀ t ∈ Ioc (0:ℝ) 1, P.y t ≤ C*t^(-a-η))
    (hX : ∀ t ∈ Ioc (0:ℝ) 1, |P.x t| ≤ C*t^(-a-η))
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1)
    (hx₁ : P.x 1 = 0) (hy₁ : P.y 1 = 1) (z : ℝ) :
    (reversedDiracGlobalSolution ha hA z 1) ⬝ᵥ (diracJ *ᵥ diracRightBoundary P.endpoint) = 0 ↔
      ∃ j : ℤ, reversedCanonicalGlobalPhase ha hC hη hη₃ hx hy hLower hUpper hX hA (z,1) =
        cjTerminalPhase P.endpoint + 2 * Real.pi * (j : ℝ) := by
  let F : C(ℝ × I, ℝ × ℝ) :=
    ⟨fun p => reversedCanonicalFrameVector P (reversedDiracGlobalSolution ha hA p.1) p.2,
      continuous_reversedCanonicalGlobalFrame ha hC hη hη₃ hx hy hLower hUpper hX hA⟩
  have hN (p : ℝ × I) : F p ≠ 0 :=
    reversedCanonicalGlobalFrame_ne_zero ha hx hy
      (fun t ht => (mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos ht.1 _)).trans_le (hLower t ht))
      hA p.1 p.2
  have hR (w : ℝ) : 0 < (F (w,0)).1 := by
    change 0 < (reversedCanonicalFrameVector P (reversedDiracGlobalSolution ha hA w) 0).1
    rw [reversedCanonicalGlobalFrame_zero]
    norm_num
  have hI (w : ℝ) : (F (w,0)).2 = 0 := by
    change (reversedCanonicalFrameVector P (reversedDiracGlobalSolution ha hA w) 0).2 = 0
    rw [reversedCanonicalGlobalFrame_zero]
  have hTerm : F (z,1) = (reversedDiracGlobalSolution ha hA z 1 0,
      reversedDiracGlobalSolution ha hA z 1 1) := by
    change reversedCanonicalFrameVector P (reversedDiracGlobalSolution ha hA z) 1 = _
    simp [reversedCanonicalFrameVector,hx₁,hy₁]
  have h := canonicalVectorPhaseLift_terminal_zero_iff F hN hR hI z P.endpoint
  rw [hTerm] at h
  have hPair : (reversedDiracGlobalSolution ha hA z 1) ⬝ᵥ (diracJ *ᵥ diracRightBoundary P.endpoint) =
      reversedDiracGlobalSolution ha hA z 1 0 - P.endpoint * reversedDiracGlobalSolution ha hA z 1 1 := by
    simp [diracJ,diracRightBoundary,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    ring
  rw [hPair]
  exact h

end SineBetaMom

end
