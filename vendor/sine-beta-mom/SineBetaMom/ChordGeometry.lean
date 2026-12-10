module

public import SineBetaMom.Ensembles
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace SineBetaMom

private theorem chord_unitPoint_add (x y : ℝ) :
    unitPoint (x + y) = unitPoint x * unitPoint y := by
  simp only [unitPoint, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem chord_unitPoint_period (n : ℤ) :
    unitPoint ((n : ℝ) * (2 * Real.pi)) = 1 := by
  unfold unitPoint
  convert Complex.exp_int_mul_two_pi_mul_I n using 2
  push_cast
  ring

private theorem norm_unitPoint_sub_unitPoint (x y : ℝ) :
    ‖unitPoint x - unitPoint y‖ = ‖unitPoint (x - y) - 1‖ := by
  have hmul : unitPoint (x - y) * unitPoint y = unitPoint x := by
    rw [← chord_unitPoint_add, sub_add_cancel]
  calc
    ‖unitPoint x - unitPoint y‖ = ‖(unitPoint (x - y) - 1) * unitPoint y‖ := by
      rw [sub_mul, hmul, one_mul]
    _ = _ := by simp [unitPoint]

/-- The chord in radians, valid for arbitrary real representatives. -/
theorem scaledChord_eq_two_mul_abs_sin (N : ℕ) (x y : ℝ) :
    scaledChord N x y = 2 * (N : ℝ) * |Real.sin ((x - y) / (2 * (N : ℝ)))| := by
  rw [scaledChord, norm_unitPoint_sub_unitPoint, unitPoint, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [← sub_div, div_div, mul_comm (N : ℝ) 2, ← mul_assoc, mul_comm (N : ℝ) 2]

private theorem scaledChord_eq_abs_sub_mul_abs_sinc {N : ℕ} (hN : 0 < N) (x y : ℝ) :
    scaledChord N x y = |x - y| * |Real.sinc ((x - y) / (2 * (N : ℝ)))| := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let t := (x - y) / (2 * (N : ℝ))
  have hs : t * Real.sinc t = Real.sin t := by
    by_cases ht : t = 0
    · simp [ht]
    · rw [Real.sinc_of_ne_zero ht]
      field_simp
  rw [scaledChord_eq_two_mul_abs_sin]
  change 2 * (N : ℝ) * |Real.sin t| = |x - y| * |Real.sinc t|
  rw [← hs, abs_mul, ← mul_assoc, show |t| = |x - y| / (2 * (N : ℝ)) by
    simp [t, abs_div, abs_of_pos hN']]
  field_simp

/-- Euclidean separation is recovered for a fixed pair of points in the large-rank limit. -/
theorem tendsto_scaledChord (x y : ℝ) :
    Tendsto (fun N : ℕ => scaledChord N x y) atTop (𝓝 |x - y|) := by
  have hdiv : Tendsto (fun N : ℕ => (x - y) / (2 * (N : ℝ))) atTop (𝓝 0) := by
    simp_rw [← div_div]
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := (Real.continuous_sinc.continuousAt.tendsto.comp hdiv).abs.const_mul |x - y|
  simp only [Real.sinc_zero, abs_one, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (scaledChord_eq_abs_sub_mul_abs_sinc hN x y).symm

/-- Geodesic separation on the circle of circumference `2πN`, in the same
units as `scaledChord`. -/
noncomputable def scaledArc (N : ℕ) (x y : ℝ) : ℝ :=
  (N : ℝ) * ‖(↑(x / (N : ℝ)) : AddCircle (2 * Real.pi)) -
    (↑(y / (N : ℝ)) : AddCircle (2 * Real.pi))‖

private theorem norm_unitPoint_sub_one_eq_arc_sin (t : ℝ) :
    ‖unitPoint t - 1‖ = 2 * Real.sin (‖(t : AddCircle (2 * Real.pi))‖ / 2) := by
  let period : ℝ := 2 * Real.pi
  let n : ℤ := round (period⁻¹ * t)
  let u := t - (n : ℝ) * period
  have hp : 0 < period := by dsimp [period]; positivity
  have hnorm : ‖(t : AddCircle period)‖ = |u| := AddCircle.norm_eq period
  have hu : |u| ≤ period / 2 := by
    simpa only [hnorm, abs_of_pos hp] using
      AddCircle.norm_le_half_period period (x := (t : AddCircle period)) hp.ne'
  have hunit : unitPoint t = unitPoint u := by
    conv_lhs => rw [show t = u + (n : ℝ) * period by dsimp [u]; ring]
    rw [chord_unitPoint_add, chord_unitPoint_period n, mul_one]
  change ‖unitPoint t - 1‖ = 2 * Real.sin (‖(t : AddCircle period)‖ / 2)
  rw [hunit, unitPoint, Complex.norm_exp_I_mul_ofReal_sub_one, hnorm,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  congr 1
  have hs : |u / 2| ≤ Real.pi := by
    rw [abs_div, abs_two]
    dsimp [period] at hu
    linarith [Real.pi_pos]
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hs, abs_div, abs_two]

theorem scaledChord_eq_arc_sin {N : ℕ} (hN : 0 < N) (x y : ℝ) :
    scaledChord N x y = 2 * (N : ℝ) * Real.sin (scaledArc N x y / (2 * (N : ℝ))) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [scaledChord, norm_unitPoint_sub_unitPoint, norm_unitPoint_sub_one_eq_arc_sin,
    scaledArc, ← QuotientAddGroup.mk_sub]
  rw [show (N : ℝ) * ‖((x / (N : ℝ) - y / (N : ℝ) : ℝ) : AddCircle (2 * Real.pi))‖ /
     (2 * (N : ℝ)) = ‖((x / (N : ℝ) - y / (N : ℝ) : ℝ) : AddCircle (2 * Real.pi))‖ / 2 by
       field_simp]
  ring

theorem scaledArc_nonneg (N : ℕ) (x y : ℝ) : 0 ≤ scaledArc N x y := by
  unfold scaledArc
  exact mul_nonneg (Nat.cast_nonneg N) (norm_nonneg _)

theorem scaledArc_le_half_period (N : ℕ) (x y : ℝ) :
    scaledArc N x y ≤ Real.pi * (N : ℝ) := by
  have h := AddCircle.norm_le_half_period (2 * Real.pi)
    (x := (↑(x / (N : ℝ)) : AddCircle (2 * Real.pi)) - (↑(y / (N : ℝ)) : AddCircle (2 * Real.pi)))
    (show (2 * Real.pi) ≠ 0 by positivity)
  rw [abs_of_pos (show 0 < 2 * Real.pi by positivity)] at h
  unfold scaledArc
  calc
    _ ≤ (N : ℝ) * ((2 * Real.pi) / 2) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N)
    _ = _ := by ring

theorem scaledChord_le_scaledArc {N : ℕ} (hN : 0 < N) (x y : ℝ) :
    scaledChord N x y ≤ scaledArc N x y := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [scaledChord_eq_arc_sin hN]
  have hsin := Real.sin_le (div_nonneg (scaledArc_nonneg N x y) (by positivity : 0 ≤ 2 * (N : ℝ)))
  exact (mul_le_mul_of_nonneg_left hsin (by positivity)).trans_eq (by field_simp)

theorem scaledArc_mul_le_scaledChord {N : ℕ} (hN : 0 < N) (x y : ℝ) :
    (2 / Real.pi) * scaledArc N x y ≤ scaledChord N x y := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hhalf : scaledArc N x y / (2 * (N : ℝ)) ≤ Real.pi / 2 := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * (N : ℝ))]
    convert scaledArc_le_half_period N x y using 1
    ring
  have hsin := Real.mul_le_sin (div_nonneg (scaledArc_nonneg N x y) (by positivity)) hhalf
  rw [scaledChord_eq_arc_sin hN]
  exact (by field_simp : (2 / Real.pi) * scaledArc N x y =
    (2 * (N : ℝ)) * (2 / Real.pi * (scaledArc N x y / (2 * (N : ℝ))))).le.trans
      (mul_le_mul_of_nonneg_left hsin (by positivity))

private theorem abs_eq_mul_norm_of_mem_spatialInterval {N : ℕ} (hN : 0 < N)
    {x : ℝ} (hx : x ∈ spatialInterval N) :
    |x| = (N : ℝ) * ‖(↑(x / (N : ℝ)) : AddCircle (2 * Real.pi))‖ := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have habs : |x| ≤ Real.pi * (N : ℝ) := abs_le.mpr ⟨by
    simpa only [neg_mul] using hx.1, hx.2.le⟩
  have hp : 0 < 2 * Real.pi := by positivity
  rw [(AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) hp.ne').mpr (by
    rw [abs_of_pos hp, abs_div, abs_of_pos hN', div_le_iff₀ hN']
    convert habs using 1
    ring)]
  rw [abs_div, abs_of_pos hN']
  field_simp

/-- On the principal chart, radial differences are dominated by geodesic distance. -/
theorem radialDist_le_scaledArc {N : ℕ} (hN : 0 < N) {x y : ℝ}
    (hx : x ∈ spatialInterval N) (hy : y ∈ spatialInterval N) :
    abs (|x| - |y|) ≤ scaledArc N x y := by
  rw [abs_eq_mul_norm_of_mem_spatialInterval hN hx, abs_eq_mul_norm_of_mem_spatialInterval hN hy,
    ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg N), scaledArc]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (Nat.cast_nonneg N)

/-- Within a half-period, the arc distance is the absolute difference of the coordinates. -/
theorem scaledArc_eq_abs_sub {N : ℕ} (hN : 0 < N) {x y : ℝ}
    (hxy : |x - y| ≤ Real.pi * (N : ℝ)) :
    scaledArc N x y = |x - y| := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp : 0 < 2 * Real.pi := by positivity
  unfold scaledArc
  rw [← QuotientAddGroup.mk_sub, ← sub_div,
    (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) hp.ne').mpr ?_]
  · rw [abs_div, abs_of_pos hN']
    field_simp
  · rw [abs_of_pos hp, abs_div, abs_of_pos hN', div_le_iff₀ hN']
    convert hxy using 1
    ring

/-- The finite-rank rescaling used after removing the marked eigenangles. -/
theorem scaledChord_rescale {n N : ℕ} (hn : 0 < n) (hN : 0 < N) (x y : ℝ) :
    scaledChord n ((n : ℝ) / (N : ℝ) * x) ((n : ℝ) / (N : ℝ) * y) =
      ((n : ℝ) / (N : ℝ)) * scaledChord N x y := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h (t : ℝ) : ((n : ℝ) / (N : ℝ) * t) / (n : ℝ) = t / (N : ℝ) := by
    field_simp
  rw [scaledChord, h, h, scaledChord, ← mul_assoc, div_mul_cancel₀ _ hN'.ne']

/-- The chord bound used to dominate the finite integrals in Proposition 2.17. -/
theorem radialDist_mul_le_scaledChord {N : ℕ} (hN : 0 < N) {x y : ℝ}
    (hx : x ∈ spatialInterval N) (hy : y ∈ spatialInterval N) :
    (2 / Real.pi) * abs (|x| - |y|) ≤ scaledChord N x y :=
  (mul_le_mul_of_nonneg_left (radialDist_le_scaledArc hN hx hy) (by positivity)).trans
    (scaledArc_mul_le_scaledChord hN x y)

/-- The §3 cutoff `min(N, d⁻¹)` with value `N` when the chord `d` is zero. -/
noncomputable def truncatedReciprocal (N : ℕ) (d : ℝ) : ℝ :=
  (N : ℝ) / max 1 ((N : ℝ) * d)

@[simp] theorem truncatedReciprocal_zero_chord (N : ℕ) :
    truncatedReciprocal N 0 = (N : ℝ) := by simp [truncatedReciprocal]

theorem truncatedReciprocal_eq_min {N : ℕ} (hN : 0 < N) {d : ℝ} (hd : 0 < d) :
    truncatedReciprocal N d = min (N : ℝ) d⁻¹ := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases le_total ((N : ℝ) * d) 1 with h | h
  · unfold truncatedReciprocal
    rw [max_eq_left h, div_one, min_eq_left]
    have h' : (N : ℝ) ≤ d⁻¹ * 1 := (le_inv_mul_iff₀ hd).mpr (by simpa [mul_comm d] using h)
    rwa [mul_one] at h'
  · rw [truncatedReciprocal, max_eq_right h, min_eq_right]
    · field_simp
    · have h' : d⁻¹ * 1 ≤ (N : ℝ) := (inv_mul_le_iff₀ hd).mpr (by simpa [mul_comm d] using h)
      rwa [mul_one] at h'

private theorem inv_max_rpow_le {z a : ℝ} (hz : 0 ≤ z) (ha : 0 ≤ a) :
    ((max 1 z)⁻¹) ^ a ≤ 2 * (1 + z ^ a)⁻¹ := by
  have hmax : 0 ≤ max 1 z := zero_le_one.trans (le_max_left ..)
  have h₁ : 1 ≤ (max 1 z) ^ a := Real.one_le_rpow (le_max_left ..) ha
  have h₂ : z ^ a ≤ (max 1 z) ^ a := Real.rpow_le_rpow hz (le_max_right ..) ha
  rw [Real.inv_rpow hmax, le_mul_inv_iff₀ (by positivity : 0 < 1 + z ^ a),
    ← div_eq_inv_mul, div_le_iff₀ (by positivity : 0 < (max 1 z) ^ a)]
  linarith

/-- The power cutoff bound after rescaling the chord by the matrix rank. -/
theorem truncatedReciprocal_rpow_le (N : ℕ) {d a : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) :
    truncatedReciprocal N d ^ a ≤ 2 * (N : ℝ) ^ a * (1 + ((N : ℝ) * d) ^ a)⁻¹ := by
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  rw [truncatedReciprocal, div_eq_mul_inv, Real.mul_rpow hN (by positivity)]
  calc
    _ ≤ (N : ℝ) ^ a * (2 * (1 + ((N : ℝ) * d) ^ a)⁻¹) :=
      mul_le_mul_of_nonneg_left (inv_max_rpow_le (mul_nonneg hN hd) ha) (Real.rpow_nonneg hN _)
    _ = _ := by ring

private theorem inv_one_add_rpow_le_of_le_mul {c s d a : ℝ} (hc : 1 ≤ c)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (ha : 0 ≤ a) (h : s ≤ c * d) :
    (1 + d ^ a)⁻¹ ≤ c ^ a * (1 + s ^ a)⁻¹ := by
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  have h₁ : 1 ≤ c ^ a := Real.one_le_rpow hc ha
  have h₂ := Real.rpow_le_rpow hs h ha
  rw [Real.mul_rpow hc₀.le hd] at h₂
  have hbase : 1 + s ^ a ≤ c ^ a * (1 + d ^ a) := by rw [mul_add, mul_one]; linarith
  have hinv := inv_anti₀ (show 0 < 1 + s ^ a by positivity) hbase
  rw [mul_inv] at hinv
  exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos hc₀ _)).mp hinv

private theorem radialDist_le_mul_scaledChord {N : ℕ} (hN : 0 < N) {x y : ℝ}
    (hx : x ∈ spatialInterval N) (hy : y ∈ spatialInterval N) :
    abs (|x| - |y|) ≤ (Real.pi / 2) * scaledChord N x y := by
  have h := radialDist_mul_le_scaledChord hN hx hy
  have hp : 0 < Real.pi := Real.pi_pos
  calc
    _ = (Real.pi / 2) * ((2 / Real.pi) * abs (|x| - |y|)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem scaledChord_nonneg (N : ℕ) (x y : ℝ) : 0 ≤ scaledChord N x y := by
  unfold scaledChord
  exact mul_nonneg (Nat.cast_nonneg N) (norm_nonneg _)

private theorem inv_one_add_scaledChord_rpow_nonneg (N : ℕ) (x y p : ℝ) :
    0 ≤ (1 + scaledChord N x y ^ p)⁻¹ :=
  inv_nonneg.mpr (add_nonneg zero_le_one (Real.rpow_nonneg (scaledChord_nonneg N x y) p))

/-- A uniform Euclidean radial envelope for the circular estimate on the moving
principal chart. This is the comparison used in the proof of Proposition 2.17. -/
theorem exists_multipointBound_scaledChord_le_radial {ℓ : ℕ} (β δ : ℝ) (r : Fin ℓ → ℝ)
    (hβ : 0 < β) (hr : ∀ j, 0 ≤ r j) (hsum : (∑ j, r j) ≤ 2 * δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 0 < N → ∀ x : Fin ℓ → ℝ,
      (∀ j, x j ∈ spatialInterval N) →
      multipointBound (scaledChord N) β δ r x ≤
        C * multipointBound (fun u v => |u - v|) β δ r (fun j => |x j|) := by
  let c := Real.pi / 2
  let a (j : Fin ℓ) := (2 * δ - ∑ i, r i) * r j / β
  let b (i j : Fin ℓ) := r i * r j / β
  have hc : 1 ≤ c := by dsimp [c]; linarith [Real.two_le_pi]
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  have ha (j : Fin ℓ) : 0 ≤ a j := div_nonneg (mul_nonneg (sub_nonneg.mpr hsum) (hr j)) hβ.le
  have hb (i j : Fin ℓ) : 0 ≤ b i j := div_nonneg (mul_nonneg (hr i) (hr j)) hβ.le
  refine ⟨(∏ j, c ^ a j) * pairProduct (fun i j => c ^ b i j), ?_, ?_⟩
  · apply mul_pos (Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hc₀ _)
    unfold pairProduct
    refine Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => ?_
    split_ifs <;> positivity
  intro N hN x hx
  let radial (i j : ℝ) := |i - j|
  have hx₀ : 0 ∈ spatialInterval N := by
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    change -Real.pi * (N : ℝ) ≤ 0 ∧ 0 < Real.pi * (N : ℝ)
    exact ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) hN'.le,
      mul_pos Real.pi_pos hN'⟩
  have hanchor :
      (∏ j, (1 + (scaledChord N (x j) 0) ^ a j)⁻¹) ≤
        (∏ j, c ^ a j) * ∏ j, (1 + (radial |x j| 0) ^ a j)⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun j _ => inv_one_add_scaledChord_rpow_nonneg N (x j) 0 (a j))
      fun j _ => ?_
    apply inv_one_add_rpow_le_of_le_mul hc (abs_nonneg _) (scaledChord_nonneg ..) (ha j)
    simpa only [radial, abs_zero, sub_zero] using radialDist_le_mul_scaledChord hN (hx j) hx₀
  have hpair :
      pairProduct (fun i j => (1 + (scaledChord N (x i) (x j)) ^ b i j)⁻¹) ≤
        pairProduct (fun i j => c ^ b i j) *
        pairProduct (fun i j => (1 + (radial |x i| |x j|) ^ b i j)⁻¹) := by
    simp only [pairProduct, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun j _ => ?_) fun i _ => ?_
    · split_ifs
      · exact inv_one_add_scaledChord_rpow_nonneg ..
      · exact zero_le_one
    · refine Finset.prod_le_prod₀ (fun j _ => by
        split_ifs
        · exact inv_one_add_scaledChord_rpow_nonneg ..
        · exact zero_le_one) fun j _ => ?_
      split_ifs with hij
      · exact inv_one_add_rpow_le_of_le_mul hc (abs_nonneg _) (scaledChord_nonneg ..) (hb i j)
          (radialDist_le_mul_scaledChord hN (hx i) (hx j))
      · simp
  have h₀ : 0 ≤ pairProduct (fun i j => (1 + (scaledChord N (x i) (x j)) ^ b i j)⁻¹) := by
    unfold pairProduct
    apply Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => ?_
    split_ifs
    · exact inv_one_add_scaledChord_rpow_nonneg ..
    · exact zero_le_one
  have h₁ : 0 ≤ (∏ j, c ^ a j) * ∏ j, (1 + (radial |x j| 0) ^ a j)⁻¹ := by positivity
  unfold multipointBound
  convert mul_le_mul hanchor hpair h₀ h₁ using 1
  ring


/-- The scaled Vandermonde converges on every fixed tuple, including repeated points. -/
theorem tendsto_pairProduct_scaledChord {m : ℕ} (β : ℝ) (hβ : 0 ≤ β) (x : Fin m → ℝ) :
    Tendsto (fun N : ℕ => pairProduct fun i j => (scaledChord N (x i) (x j)) ^ β) atTop
      (𝓝 (pairProduct fun i j => |x i - x j| ^ β)) := by
  unfold pairProduct
  refine tendsto_finsetProd Finset.univ fun i _ => tendsto_finsetProd Finset.univ fun j _ => ?_
  by_cases h : i < j
  · simp only [ite_eq_left h]
    exact (tendsto_scaledChord (x i) (x j)).rpow_const (Or.inr hβ)
  · simpa only [ite_eq_right h] using tendsto_const_nhds

private theorem tendsto_inv_one_add_scaledChord_rpow {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    Tendsto (fun N : ℕ => (1 + scaledChord N x y ^ a)⁻¹) atTop (𝓝 ((1 + |x - y| ^ a)⁻¹)) := by
  apply (((tendsto_scaledChord x y).rpow_const (Or.inr ha)).const_add (1 : ℝ)).inv₀
  exact (add_pos_of_pos_of_nonneg zero_lt_one (Real.rpow_nonneg (abs_nonneg _) _)).ne'

/-- On fixed tuples the circular upper bound converges to the real-line bound. -/
theorem tendsto_multipointBound_scaledChord {ℓ : ℕ} (β δ : ℝ) (r x : Fin ℓ → ℝ)
    (hβ : 0 < β) (hr : ∀ j, 0 ≤ r j) (hsum : (∑ j, r j) ≤ 2 * δ) :
    Tendsto (fun N : ℕ => multipointBound (scaledChord N) β δ r x) atTop
      (𝓝 (multipointBound (fun u v => |u - v|) β δ r x)) := by
  unfold multipointBound pairProduct
  refine Tendsto.mul (tendsto_finsetProd Finset.univ fun j _ => ?_)
    (tendsto_finsetProd Finset.univ fun i _ => tendsto_finsetProd Finset.univ fun j _ => ?_)
  · exact tendsto_inv_one_add_scaledChord_rpow
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hsum) (hr j)) hβ.le) (x j) 0
  · by_cases h : i < j
    · simp only [ite_eq_left h]
      exact tendsto_inv_one_add_scaledChord_rpow (div_nonneg (mul_nonneg (hr i) (hr j)) hβ.le)
        (x i) (x j)
    · simpa only [ite_eq_right h] using tendsto_const_nhds

end SineBetaMom

end
