module

public import SineBetaMom.SzegoGrowth
public import SineBetaMom.SzegoOneStep
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace SineBetaMom

private theorem unitPoint_nat_mul (n : ℕ) (x : ℝ) :
    unitPoint ((n : ℝ) * x) = unitPoint x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, unitPoint_add, ih, pow_succ]

private theorem norm_unitPoint_sub_one (x y : ℝ) :
    ‖unitPoint (x - y) - 1‖ = ‖unitPoint x - unitPoint y‖ := by
  calc
    _ = ‖(unitPoint (x - y) - 1) * unitPoint y‖ := by
      rw [norm_mul, norm_unitPoint, mul_one]
    _ = _ := by rw [sub_mul, one_mul, ← unitPoint_add, sub_add_cancel]

private theorem arc_to_phase_chord (x y : ℝ) :
    (2 / Real.pi) * scaledArc 1 x y ≤ ‖unitPoint (x - y) - 1‖ := by
  rw [norm_unitPoint_sub_one]
  simpa only [scaledChord, Nat.cast_one, div_one, one_mul] using
    scaledArc_mul_le_scaledChord (N := 1) (by decide) x y

private theorem norm_geometricSum_le_cutoff (l : ℕ) {x y d : ℝ} (hd : 0 ≤ d)
    (hdxy : d ≤ scaledArc 1 x y) :
    ‖∑ k ∈ Finset.range l, unitPoint (x - y) ^ k‖ ≤
      Real.pi * truncatedReciprocal l d := by
  let z := unitPoint (x - y)
  let S := ∑ k ∈ Finset.range l, z ^ k
  have hz : ‖z‖ = 1 := norm_unitPoint _
  have hTriangle : ‖S‖ ≤ (l : ℝ) :=
    (norm_sum_le _ _).trans_eq (by simp [norm_pow, hz])
  have hPi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  change ‖S‖ ≤ _
  by_cases hl : 0 < l
  · rcases hd.eq_or_lt with heq | hd
    · subst d
      rw [truncatedReciprocal_zero_chord]
      exact hTriangle.trans (le_mul_of_one_le_left (Nat.cast_nonneg l) hPi)
    have hChord : (2 / Real.pi) * d ≤ ‖z - 1‖ :=
      (mul_le_mul_of_nonneg_left hdxy (by positivity)).trans (arc_to_phase_chord x y)
    have hZ : 0 < ‖z - 1‖ := (show 0 < (2 / Real.pi) * d by positivity).trans_le hChord
    have hIdentity : ‖S‖ * ‖z - 1‖ = ‖z ^ l - 1‖ := by
      rw [← norm_mul, geom_sum_mul]
    have hTwo : ‖z ^ l - 1‖ ≤ 2 := by
      simpa [norm_pow, hz, one_add_one_eq_two] using norm_sub_le (z ^ l) (1 : ℂ)
    have hQuotient : ‖S‖ ≤ 2 / ‖z - 1‖ :=
      (le_div_iff₀ hZ).mpr (hIdentity.trans_le hTwo)
    have hArcBound : (2 : ℝ) / ‖z - 1‖ ≤ Real.pi / d := by
      apply (div_le_div_iff₀ hZ hd).mpr
      have h := (div_le_iff₀ Real.pi_pos).mp
        (show (2 * d) / Real.pi ≤ ‖z - 1‖ by simpa [div_mul_eq_mul_div] using hChord)
      simpa [mul_comm Real.pi] using h
    rw [truncatedReciprocal_eq_min hl hd, mul_min_of_nonneg _ _ Real.pi_pos.le]
    exact le_min
      (hTriangle.trans (le_mul_of_one_le_left (Nat.cast_nonneg l) hPi))
      (hQuotient.trans (hArcBound.trans_eq (div_eq_mul_inv _ _)))
  · have hzero : l = 0 := by omega
    simp [hzero, S, truncatedReciprocal]

private theorem norm_phaseAmplitude_sq {p : ℕ} (r a x : Fin p → ℝ) (k : ℕ) :
    ‖phaseAmplitude r (fun i => unitPoint (a i + (k : ℝ) * x i))‖ ^ (2 : ℕ) =
      ∑ i, ∑ j, r i * r j *
        (unitPoint ((a i - a j) + (k : ℝ) * (x i - x j))).re := by
  let U (i : Fin p) := (r i : ℂ) * unitPoint (a i + (k : ℝ) * x i)
  change ‖∑ i, U i‖ ^ (2 : ℕ) = _
  have hTerm (i j : Fin p) :
      U i * conj (U j) = ((r i * r j : ℝ) : ℂ) *
        unitPoint ((a i - a j) + (k : ℝ) * (x i - x j)) := by
    dsimp [U]
    rw [map_mul, Complex.conj_ofReal, ← Complex.inv_eq_conj (norm_unitPoint _),
      ← unitPoint_neg, Complex.ofReal_mul]
    calc
      _ = ((r i : ℂ) * (r j : ℂ)) *
          (unitPoint (a i + (k : ℝ) * x i) * unitPoint (-(a j + (k : ℝ) * x j))) := by ring
      _ = _ := by
        rw [← unitPoint_add]
        congr 2
        ring
  calc
    _ = ((∑ i, U i) * conj (∑ i, U i)).re := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    _ = ∑ i, ∑ j, (U i * conj (U j)).re := by
      simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [hTerm, Complex.re_ofReal_mul]

private theorem sum_norm_phaseAmplitude_sq {p : ℕ} (r a x : Fin p → ℝ) (l : ℕ) :
    (∑ k ∈ Finset.range l,
      ‖phaseAmplitude r (fun i => unitPoint (a i + (k : ℝ) * x i))‖ ^ (2 : ℕ)) =
      ∑ i, ∑ j, r i * r j *
        (unitPoint (a i - a j) * (∑ k ∈ Finset.range l, unitPoint (x i - x j) ^ k)).re := by
  simp_rw [norm_phaseAmplitude_sq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [unitPoint_add, unitPoint_nat_mul]
  rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum]

/-- The frozen-phase sum in Proposition 3.2, with the diagonal term retained
exactly and the off-diagonal terms bounded by the circular separation. -/
theorem sum_norm_phaseAmplitude_sq_le {p : ℕ} (r a x : Fin p → ℝ) (l : ℕ)
    {d : ℝ} (hd : IsMinimumArcSeparation x d) :
    (∑ k ∈ Finset.range l, ‖phaseAmplitude r (fun i => unitPoint (a i + (k : ℝ) * x i))‖ ^ (2 : ℕ)) ≤
      (l : ℝ) * (∑ i, (r i) ^ (2 : ℕ)) +
        Real.pi * (∑ i, |r i|) ^ (2 : ℕ) * truncatedReciprocal l d := by
  classical
  rw [sum_norm_phaseAmplitude_sq]
  let Z (i j : Fin p) :=
    unitPoint (a i - a j) * (∑ k ∈ Finset.range l, unitPoint (x i - x j) ^ k)
  let A := Real.pi * truncatedReciprocal l d
  have hA : 0 ≤ A := mul_nonneg Real.pi_pos.le
    (div_nonneg (Nat.cast_nonneg l) (zero_le_one.trans (le_max_left _ _)))
  have hd₀ : 0 ≤ d := by
    obtain ⟨i, j, _, h⟩ := hd.2
    rw [h]
    exact scaledArc_nonneg _ _ _
  have hDiag (i : Fin p) : r i * r i * (Z i i).re = (l : ℝ) * (r i) ^ (2 : ℕ) := by
    simp [Z]
    ring
  have hCross (i j : Fin p) (hij : i ≠ j) :
      r i * r j * (Z i j).re ≤ |r i| * |r j| * A := by
    have hZ : ‖Z i j‖ ≤ A := by
      dsimp [Z]
      rw [norm_mul, norm_unitPoint, one_mul]
      exact norm_geometricSum_le_cutoff l hd₀ (hd.1 i j hij)
    calc
      _ ≤ |r i * r j * (Z i j).re| := le_abs_self _
      _ = |r i| * |r j| * |(Z i j).re| := by rw [abs_mul, abs_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hZ) (by positivity)
  have hSum (i : Fin p) :
      (∑ j, r i * r j * (Z i j).re) ≤
        (l : ℝ) * (r i) ^ (2 : ℕ) + ∑ j, |r i| * |r j| * A := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hDiag]
    apply add_le_add le_rfl
    refine (Finset.sum_le_sum (fun j hj => hCross i j (Finset.ne_of_mem_erase hj).symm)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun j _ _ => by positivity)
  calc
    _ ≤ ∑ i, ((l : ℝ) * (r i) ^ (2 : ℕ) + ∑ j, |r i| * |r j| * A) :=
      Finset.sum_le_sum (fun i _ => hSum i)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, A]
      rw [← Finset.sum_mul]
      ring

/-- Choose a positive threshold for the phase fluctuation error in
Proposition 3.2. Adding one under the square root covers equal block and
starting ranks with the same uniform constant. -/
theorem exists_szegoBlock_threshold {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j l : ℕ), 0 < l → l ≤ j →
      ∃ t : ℝ, 0 < t ∧
        (l : ℝ) / ((j : ℝ) + 1) *
          (t + Real.exp (-(t ^ (2 : ℕ) * β * (j : ℝ) / (16 * (l : ℝ))))) +
          (l : ℝ) / ((j : ℝ) + 1) ^ (2 : ℕ) ≤
        C * ((l : ℝ) / ((j : ℝ) + 1)) ^ (3 / 2 : ℝ) *
          (1 + Real.sqrt (Real.log (((j : ℝ) + 1) / ((l : ℝ) + 1)))) := by
  let c₀ := Real.sqrt (16 / β)
  let C := c₀ + Real.sqrt 2 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro j l hl hlj
  let J := (j : ℝ) + 1
  let a := (l : ℝ) / J
  let R := J / ((l : ℝ) + 1)
  let L := Real.log R
  let c := 8 * (l : ℝ) / (β * (j : ℝ))
  let t := Real.sqrt (c * (1 + L))
  have hj : 0 < j := hl.trans_le hlj
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hl' : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hl₁ : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hJ : 0 < J := by dsimp [J]; positivity
  have hJ₁ : 1 ≤ J := by dsimp [J]; linarith
  have ha : 0 < a := div_pos hl' hJ
  have hR : 0 < R := div_pos hJ (by positivity)
  have hR₁ : 1 ≤ R := (one_le_div (by positivity)).mpr
    (add_le_add (Nat.cast_le.mpr hlj) le_rfl)
  have hL : 0 ≤ L := Real.log_nonneg hR₁
  have hc : 0 < c := by dsimp [c]; positivity
  have ht : 0 < t := Real.sqrt_pos.2 (mul_pos hc (by positivity))
  refine ⟨t, ht, ?_⟩
  have hJ₂ : J ≤ 2 * (j : ℝ) := by dsimp [J]; linarith
  have hScale : (l : ℝ) / (j : ℝ) ≤ 2 * a := by
    change (l : ℝ) / (j : ℝ) ≤ 2 * ((l : ℝ) / J)
    rw [← mul_div_assoc, div_le_div_iff₀ hj' hJ]
    exact (mul_le_mul_of_nonneg_left hJ₂ hl'.le).trans_eq (by ring)
  have hcScale : c ≤ (16 / β) * a := by
    calc
      _ = (8 / β) * ((l : ℝ) / (j : ℝ)) := by
        dsimp [c]
        field_simp [hβ.ne', hj'.ne']
      _ ≤ (8 / β) * (2 * a) := mul_le_mul_of_nonneg_left hScale (by positivity)
      _ = _ := by ring
  have hRootAdd : Real.sqrt (1 + L) ≤ 1 + Real.sqrt L := by
    refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hL, Real.sqrt_nonneg L]
  have hThreshold : t ≤ c₀ * Real.sqrt a * (1 + Real.sqrt L) := by
    calc
      _ ≤ Real.sqrt ((16 / β) * a * (1 + L)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hcScale (by positivity))
      _ = c₀ * Real.sqrt a * Real.sqrt (1 + L) := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ (16 / β) * a),
          Real.sqrt_mul (by positivity : 0 ≤ 16 / β)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hRootAdd (by positivity)
  have hExponent : -(t ^ (2 : ℕ) * β * (j : ℝ) / (16 * (l : ℝ))) = -(1 + L) / 2 := by
    change -(Real.sqrt (c * (1 + L)) ^ (2 : ℕ) * β * (j : ℝ) / (16 * (l : ℝ))) = _
    rw [Real.sq_sqrt (mul_nonneg hc.le (by positivity))]
    dsimp [c]
    field_simp [hβ.ne', hj'.ne', hl'.ne']
    ring
  have hExp : Real.exp (-(t ^ (2 : ℕ) * β * (j : ℝ) / (16 * (l : ℝ)))) ≤
      Real.sqrt 2 * Real.sqrt a := by
    calc
      _ ≤ Real.exp (-L / 2) := by
        rw [hExponent]
        exact Real.exp_le_exp.mpr (by linarith)
      _ = Real.sqrt R⁻¹ := by
        rw [Real.sqrt_eq_rpow, Real.inv_rpow hR.le, ← Real.rpow_neg hR.le,
          Real.rpow_def_of_pos hR]
        congr 1
        dsimp [L]
        ring
      _ ≤ Real.sqrt (2 * a) := by
        apply Real.sqrt_le_sqrt
        change (J / ((l : ℝ) + 1))⁻¹ ≤ 2 * ((l : ℝ) / J)
        rw [inv_div, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) hJ.le
      _ = _ := Real.sqrt_mul (by norm_num) _
  have hLf : 1 ≤ 1 + Real.sqrt L := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hTotal : t + Real.exp (-(t ^ (2 : ℕ) * β * (j : ℝ) / (16 * (l : ℝ)))) ≤
      (c₀ + Real.sqrt 2) * Real.sqrt a * (1 + Real.sqrt L) := by
    have hExp' := hExp.trans
      (le_mul_of_one_le_right (show 0 ≤ Real.sqrt 2 * Real.sqrt a by positivity) hLf)
    exact (add_le_add hThreshold hExp').trans_eq (by ring)
  have hInvOne : J⁻¹ ≤ 1 := (inv_le_one₀ hJ).mpr hJ₁
  have hInvA : J⁻¹ ≤ a := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right hl₁ hJ.le
  have hInvSq : J⁻¹ ^ (2 : ℕ) ≤ a := by
    rw [pow_two]
    exact (mul_le_of_le_one_right (inv_nonneg.mpr hJ.le) hInvOne).trans hInvA
  have hInvRoot : J⁻¹ ≤ Real.sqrt a := by
    apply (Real.le_sqrt (inv_nonneg.mpr hJ.le) ha.le).mpr
    exact hInvSq
  have hRemainder : (l : ℝ) / J ^ (2 : ℕ) ≤ a * Real.sqrt a := by
    calc
      _ = a * J⁻¹ := by dsimp [a]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hInvRoot ha.le
  have hPow : a * Real.sqrt a = a ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    nth_rw 1 [← Real.rpow_one a]
    rw [← Real.rpow_add ha]
    norm_num
  change a * (t + Real.exp (-(t ^ (2 : ℕ) * β * (j : ℝ) / (16 * (l : ℝ))))) +
      (l : ℝ) / J ^ (2 : ℕ) ≤ C * a ^ (3 / 2 : ℝ) * (1 + Real.sqrt L)
  calc
    _ ≤ a * ((c₀ + Real.sqrt 2) * Real.sqrt a * (1 + Real.sqrt L)) + a * Real.sqrt a :=
      add_le_add (mul_le_mul_of_nonneg_left hTotal ha.le) hRemainder
    _ ≤ a * ((c₀ + Real.sqrt 2) * Real.sqrt a * (1 + Real.sqrt L)) +
        a * Real.sqrt a * (1 + Real.sqrt L) :=
      add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hLf)
    _ = _ := by rw [← hPow]; dsimp [C]; ring

/-- After the frozen-phase step, the exponent has precisely the diagonal,
separation, and fluctuation terms displayed in Proposition 3.2. The threshold
is fixed before the angles and phases are supplied. -/
theorem exists_szegoBlock_exponent_bound {β : ℝ} (hβ : 0 < β)
    {p : ℕ} (r : Fin p → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j l : ℕ), 0 < l → l ≤ j →
      ∃ t : ℝ, 0 < t ∧ ∀ (x : Fin p → ℝ) (d : ℝ), IsMinimumArcSeparation x d →
        ∀ a : Fin p → ℝ,
          (∑ k ∈ Finset.range l,
            ‖phaseAmplitude r (fun i => unitPoint (a i + (k : ℝ) * x i))‖ ^ (2 : ℕ)) /
              (2 * β * ((j : ℝ) + 1)) +
            K * ((l : ℝ) / ((j : ℝ) + 1) *
              (t + Real.exp (-(t ^ (2 : ℕ) * β * (j : ℝ) / (16 * (l : ℝ))))) +
              (l : ℝ) / ((j : ℝ) + 1) ^ (2 : ℕ)) ≤
          (l : ℝ) / ((j : ℝ) + 1) * szegoMomentGrowthExponent β r +
            C / ((j : ℝ) + 1) * truncatedReciprocal l d +
            C * ((l : ℝ) / ((j : ℝ) + 1)) ^ (3 / 2 : ℝ) *
              (1 + Real.sqrt (Real.log (((j : ℝ) + 1) / ((l : ℝ) + 1)))) := by
  obtain ⟨B, hB, hThreshold⟩ := exists_szegoBlock_threshold hβ
  let A := Real.pi * (∑ i, |r i|) ^ (2 : ℕ) / (2 * β)
  let C := A + K * B + 1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hAC : A ≤ C := by dsimp [C]; nlinarith
  have hBC : K * B ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro j l hl hlj
  obtain ⟨t, ht, hThr⟩ := hThreshold j l hl hlj
  refine ⟨t, ht, ?_⟩
  intro x d hd a
  let J := (j : ℝ) + 1
  let L := Real.log (J / ((l : ℝ) + 1))
  let rho := (l : ℝ) / J
  let err := rho ^ (3 / 2 : ℝ) * (1 + Real.sqrt L)
  let cut := truncatedReciprocal l d
  let S := ∑ k ∈ Finset.range l,
    ‖phaseAmplitude r (fun i => unitPoint (a i + (k : ℝ) * x i))‖ ^ (2 : ℕ)
  let T := rho * (t + Real.exp (-(t ^ (2 : ℕ) * β * (j : ℝ) / (16 * (l : ℝ))))) +
    (l : ℝ) / J ^ (2 : ℕ)
  have hJ : 0 < J := by dsimp [J]; positivity
  have hGeom : S / (2 * β * J) ≤ rho * szegoMomentGrowthExponent β r + A / J * cut := by
    have H := div_le_div_of_nonneg_right (sum_norm_phaseAmplitude_sq_le r a x l hd)
      (by positivity : 0 ≤ 2 * β * J)
    refine H.trans_eq ?_
    dsimp [rho, A, cut, szegoMomentGrowthExponent]
    field_simp [hβ.ne', hJ.ne']
  have hCut : 0 ≤ cut := div_nonneg (Nat.cast_nonneg l) (zero_le_one.trans (le_max_left _ _))
  have hErr : 0 ≤ err := by dsimp [err, rho]; positivity
  have hBndA : A / J * cut ≤ C / J * cut :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hAC hJ.le) hCut
  have hBndB : K * T ≤ C * err := by
    calc
      _ ≤ K * (B * err) := by
        apply mul_le_mul_of_nonneg_left _ hK
        simpa only [T, err, rho, L, J, mul_assoc] using hThr
      _ = K * B * err := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hBC hErr
  change S / (2 * β * J) + K * T ≤
    rho * szegoMomentGrowthExponent β r + C / J * cut + _
  exact (add_le_add (hGeom.trans (add_le_add le_rfl hBndA)) hBndB).trans_eq (by dsimp [err]; ring)

end SineBetaMom

end
