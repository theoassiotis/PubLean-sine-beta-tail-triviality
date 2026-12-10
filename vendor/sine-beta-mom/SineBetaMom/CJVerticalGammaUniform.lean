module

public import SineBetaMom.CJVerticalGamma
public import SineBetaMom.CJHyperbolicMomentsBetaPrime
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace SineBetaMom

/-- The log Gamma ratio for a signed vertical tilt. The differences are
ordered with the lower shape first. -/
noncomputable def cjVerticalGammaLog (a d lam : ℝ) : ℝ :=
  Real.log (Real.Gamma (a+lam)) - Real.log (Real.Gamma a) +
    (Real.log (Real.Gamma (a+d-lam)) - Real.log (Real.Gamma (a+d)))

noncomputable def cjVerticalGammaErrorCoeff (q : ℝ) : ℝ :=
  4*|q|^3 + |q-1/2| * q^2/2 + 48*|q|

private noncomputable def gammaShiftError (a q : ℝ) : ℝ :=
  Real.log (Real.Gamma (a+q))-Real.log (Real.Gamma a)-q*Real.log a-q*(q-1)/(2*a)

theorem abs_cjVerticalGammaLog_large {a d lam : ℝ} (ha : 1 ≤ a)
    (hlam : 2*|lam| ≤ a) (hdlam : 2*|d-lam| ≤ a) (hd : 2*|d| ≤ a) :
    |cjVerticalGammaLog a d lam + lam*(d-lam)/a| ≤
      (cjVerticalGammaErrorCoeff lam + cjVerticalGammaErrorCoeff (d-lam) + cjVerticalGammaErrorCoeff d)/a^2 := by
  have hap : 0 < a := by linarith
  have he : cjVerticalGammaLog a d lam + lam*(d-lam)/a =
      gammaShiftError a lam + gammaShiftError a (d-lam) - gammaShiftError a d := by
    unfold cjVerticalGammaLog gammaShiftError
    rw [show a+d-lam = a+(d-lam) by ring]
    field_simp [hap.ne']
    ring
  rw [he]
  calc
    _ ≤ |gammaShiftError a lam + gammaShiftError a (d-lam)| + |gammaShiftError a d| := abs_sub ..
    _ ≤ (|gammaShiftError a lam|+|gammaShiftError a (d-lam)|)+|gammaShiftError a d| :=
      add_le_add (abs_add_le ..) le_rfl
    _ ≤ (cjVerticalGammaErrorCoeff lam/a^2+cjVerticalGammaErrorCoeff (d-lam)/a^2)+cjVerticalGammaErrorCoeff d/a^2 :=
      add_le_add (add_le_add (log_gammaShift_remainder ha hlam) (log_gammaShift_remainder ha hdlam))
        (log_gammaShift_remainder ha hd)
    _ = _ := by ring

/-- The errors in the vertical log-moment expansion are absolutely summable
along the lattice of positive shapes. The finitely many low ranks are included. -/
theorem summable_abs_cjVerticalGammaLog_remainder {a : ℝ} (ha : 0 < a) (d lam : ℝ) :
    Summable (fun j : ℕ => |cjVerticalGammaLog (a*((j:ℝ)+1)) d lam + lam*(d-lam)/(a*((j:ℝ)+1))|) := by
  let C := cjVerticalGammaErrorCoeff lam+cjVerticalGammaErrorCoeff (d-lam)+cjVerticalGammaErrorCoeff d
  have hS : Summable (fun j : ℕ => 1/(((j : ℝ)+1)^2)) := by
    have hh : Summable (fun j : ℕ => 1/(j:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hh
  apply Summable.of_norm_bounded_eventually_nat (hS.mul_left (C/a^2))
  have hA : Tendsto (fun j : ℕ => a*((j:ℝ)+1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop ha
  filter_upwards [hA.eventually_ge_atTop (max 1 (max (2*|lam|) (max (2*|d-lam|) (2*|d|))))] with j hj
  rw [Real.norm_eq_abs, abs_abs]
  calc
    _ ≤ C/(a*((j:ℝ)+1))^2 := abs_cjVerticalGammaLog_large
      ((le_max_left _ _).trans hj) ((le_max_left _ _).trans ((le_max_right _ _).trans hj))
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hj)))
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hj)))
    _ = _ := by
      have hjp : (0 : ℝ) < (j:ℝ)+1 := by positivity
      field_simp [ha.ne', hjp.ne']

theorem sum_range_rev_shape_eq_suffix {E : Type*} [AddCommMonoid E]
    (f : ℕ → E) {n k : ℕ} (hk : k ≤ n) :
    ∑ j ∈ Finset.range k, f (n-1-j) = ∑ j ∈ Finset.range n \ Finset.range (n-k), f j := by
  classical
  calc
    _ = ∑ j ∈ Finset.range k, f (n-k+j) := by
      rw [← Finset.sum_range_reflect (fun j => f (n-k+j)) k]
      apply Finset.sum_congr rfl
      intro j hj
      congr 1
      have h := Finset.mem_range.mp hj
      omega
    _ = _ := by
      symm
      apply Finset.sum_bij (fun j _ => j-(n-k))
      · intro j hj
        have hj' : j < n ∧ n-k ≤ j := by simpa using hj
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb he
        have ha' : a < n ∧ n-k ≤ a := by simpa using ha
        have hb' : b < n ∧ n-k ≤ b := by simpa using hb
        omega
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        refine ⟨n-k+j, ?_, by omega⟩
        simp only [Finset.mem_sdiff, Finset.mem_range, not_lt]
        omega
      · intro j hj
        have hj' : j < n ∧ n-k ≤ j := by simpa using hj
        congr 1
        omega

private theorem harmonicLog_remainder_bounds (n : ℕ) :
    0 ≤ (harmonic n : ℝ)-Real.log ((n:ℝ)+1) ∧ (harmonic n : ℝ)-Real.log ((n:ℝ)+1) ≤ 1 := by
  have hL := log_add_one_le_harmonic n
  have hU := harmonic_le_one_add_log n
  constructor
  · exact sub_nonneg.mpr (by simpa using hL)
  · by_cases h : n = 0
    · simp [h]
    have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hh := Real.log_le_log hn (by linarith : (n:ℝ) ≤ (n:ℝ)+1)
    linarith

private theorem harmonicSuffix_error {n k : ℕ} (hk : k ≤ n) :
    |(∑ j ∈ Finset.range n \ Finset.range (n-k), 1/((j:ℝ)+1)) +
      Real.log (1-(k:ℝ)/((n:ℝ)+1))| ≤ 1 := by
  classical
  have hsub : Finset.range (n-k) ⊆ Finset.range n := Finset.range_mono (Nat.sub_le _ _)
  have hH := Finset.sum_sdiff (f := fun j : ℕ => 1/((j:ℝ)+1)) hsub
  have hCast (m : ℕ) : (∑ j ∈ Finset.range m, 1/((j:ℝ)+1)) = (harmonic m : ℝ) := by
    simp [harmonic, Rat.cast_sum, Rat.cast_inv, one_div, Nat.cast_add]
  rw [hCast, hCast] at hH
  have hRatio : 1-(k:ℝ)/((n:ℝ)+1) = (((n-k : ℕ):ℝ)+1) / ((n:ℝ)+1) := by
    rw [Nat.cast_sub hk]
    field_simp
    ring
  have H : (∑ j ∈ Finset.range n \ Finset.range (n-k), 1/((j:ℝ)+1)) +
      Real.log (1-(k:ℝ)/((n:ℝ)+1)) =
      ((harmonic n : ℝ)-Real.log ((n:ℝ)+1))-
        ((harmonic (n-k) : ℝ)-Real.log (((n-k : ℕ):ℝ)+1)) := by
    rw [hRatio, Real.log_div (by positivity) (by positivity)]
    linarith
  rw [H]
  obtain ⟨h₁,h₂⟩ := harmonicLog_remainder_bounds n
  obtain ⟨h₃,h₄⟩ := harmonicLog_remainder_bounds (n-k)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The uniform signed log-moment approximation on every finite prefix,
including the final disk step and the empty prefix. -/
theorem exists_abs_sum_cjVerticalGammaLog_le {β : ℝ} (hβ : 0 < β) (d lam : ℝ) :
    ∃ C ≥ 0, ∀ n k : ℕ, k ≤ n →
      |(∑ j ∈ Finset.range k, cjVerticalGammaLog (β*((n-j : ℕ):ℝ)/2) d lam) -
        (2*lam*(d-lam)/β)*Real.log (1-(k:ℝ)/((n:ℝ)+1))| ≤ C := by
  classical
  let a := β/2
  let q := lam*(d-lam)/a
  let e (j : ℕ) := cjVerticalGammaLog (a*((j:ℝ)+1)) d lam + lam*(d-lam)/(a*((j:ℝ)+1))
  have ha : 0 < a := by dsimp [a]; positivity
  have hS : Summable (fun j => |e j|) := summable_abs_cjVerticalGammaLog_remainder ha d lam
  let C := (∑' j, |e j|)+|q|
  have hC : 0 ≤ C := add_nonneg (tsum_nonneg fun _ => abs_nonneg _) (abs_nonneg _)
  refine ⟨C, hC, fun n k hk => ?_⟩
  let I := Finset.range n \ Finset.range (n-k)
  have hShape : (∑ j ∈ Finset.range k, cjVerticalGammaLog (β*((n-j : ℕ):ℝ)/2) d lam) =
      ∑ j ∈ I, cjVerticalGammaLog (a*((j:ℝ)+1)) d lam := by
    rw [← sum_range_rev_shape_eq_suffix _ hk]
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    have h : j < k := Finset.mem_range.mp hj
    rw [← Nat.cast_succ, show n-j = (n-1-j).succ by omega]
    dsimp [a]
    ring
  have hq : 2*lam*(d-lam)/β = q := by dsimp [q,a]; field_simp [hβ.ne'] <;> ring
  rw [hShape, hq]
  have hE : (∑ j ∈ I, e j) = (∑ j ∈ I, cjVerticalGammaLog (a*((j:ℝ)+1)) d lam) +
      q*(∑ j ∈ I, 1/((j:ℝ)+1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [e,q]
    have hjp : (0 : ℝ) < (j:ℝ)+1 := by positivity
    field_simp [ha.ne', hjp.ne']
  have hAbs : |∑ j ∈ I, e j| ≤ ∑' j, |e j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (hS.sum_le_tsum _ (fun j _ => abs_nonneg _))
  have hH := harmonicSuffix_error hk
  change |(∑ j ∈ I, 1/((j:ℝ)+1)) + Real.log (1-(k:ℝ)/((n:ℝ)+1))| ≤ 1 at hH
  have heq : (∑ j ∈ I, cjVerticalGammaLog (a*((j:ℝ)+1)) d lam) -
      q*Real.log (1-(k:ℝ)/((n:ℝ)+1)) =
      (∑ j ∈ I, e j)-q*((∑ j ∈ I, 1/((j:ℝ)+1)) + Real.log (1-(k:ℝ)/((n:ℝ)+1))) := by
    rw [hE]
    ring
  rw [heq]
  calc
    _ ≤ |∑ j ∈ I, e j| + |q*((∑ j ∈ I, 1/((j:ℝ)+1)) + Real.log (1-(k:ℝ)/((n:ℝ)+1)))| := abs_sub ..
    _ ≤ C := by
      rw [abs_mul]
      exact add_le_add hAbs (mul_le_of_le_one_right (abs_nonneg _) hH)

end SineBetaMom

end
