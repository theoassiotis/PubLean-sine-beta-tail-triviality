module

public import SineBetaMom.CayleyCoordinates
public import SineBetaMom.FiniteCorrelation

@[expose] public section

open scoped BigOperators

namespace SineBetaMom

private theorem pairProduct_mul_local {N : ℕ} (f g : Fin N → Fin N → ℝ) :
    pairProduct (fun i j => f i j * g i j) = pairProduct f * pairProduct g := by
  unfold pairProduct
  simp_rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by split <;> simp

private theorem pairProduct_endpoint_factors {N : ℕ} (g : Fin N → ℝ) :
    pairProduct (fun i j => g i * g j) = ∏ i, (g i) ^ (N - 1) := by
  induction N with
  | zero => simp [pairProduct]
  | succ n ih =>
      cases n with
      | zero => simp [pairProduct]
      | succ n =>
          have hSplit (f : Fin (n + 2) → Fin (n + 2) → ℝ) :
              pairProduct f = (∏ j : Fin (n + 1), f 0 j.succ) *
                pairProduct (fun i j => f i.succ j.succ) := by
            simp [pairProduct, Fin.prod_univ_succ, Fin.succ_lt_succ_iff]
          rw [hSplit, ih (fun i => g i.succ), Fin.prod_univ_succ (fun i => g i ^ (n+2-1))]
          rw [Finset.prod_mul_distrib]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
          change (g 0 ^ (n+1) * ∏ j : Fin (n+1), g j.succ) *
              (∏ j : Fin (n+1), g j.succ ^ n) = g 0 ^ (n+1) *
                (∏ j : Fin (n+1), g j.succ ^ (n+1))
          rw [mul_assoc, ← Finset.prod_mul_distrib]
          congr 1
          exact Finset.prod_congr rfl (fun i _ => (pow_succ' _ _).symm)

private theorem cayleyChord_rpow (β u v : ℝ) :
    ‖unitPoint (cayleyAngle u) - unitPoint (cayleyAngle v)‖ ^ β =
      |u - v| ^ β * ((2 / (1 + u^2)) ^ (β / 2) * (2 / (1 + v^2)) ^ (β / 2)) := by
  let d (x : ℝ) := 1 + x ^ 2
  have hd (x : ℝ) : 0 < d x := by unfold d; positivity
  have hRoot (x : ℝ) : Real.sqrt (2 / d x) = Real.sqrt 2 / Real.sqrt (d x) :=
    Real.sqrt_div (by norm_num) _
  have hChord :
      ‖unitPoint (cayleyAngle u) - unitPoint (cayleyAngle v)‖ =
        |u - v| * (Real.sqrt (2 / d u) * Real.sqrt (2 / d v)) := by
    rw [norm_unitPoint_cayleyAngle_sub, hRoot, hRoot, div_mul_div_comm,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    unfold d
    ring
  rw [hChord, Real.mul_rpow (abs_nonneg _) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity : 0 ≤ 2 / d u), ← Real.rpow_mul (by positivity : 0 ≤ 2 / d v)]
  unfold d
  ring_nf

private theorem cayleyOneBody_rpow (δ u : ℝ) :
    ‖1 - unitPoint (cayleyAngle u)‖ ^ (2 * δ) =
      (2 : ℝ) ^ (2 * δ) * (1 + u^2) ^ (-δ) := by
  rw [norm_one_sub_unitPoint_cayleyAngle, Real.div_rpow (by norm_num) (by positivity),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ 1 + u^2),
    Real.rpow_neg (by positivity : 0 ≤ 1 + u^2), div_eq_mul_inv]
  ring_nf

/-- The labelled Hua–Pickrell density before normalization, at a real tilt. -/
noncomputable def cayleyHuaPickrellWeight {N : ℕ} (β δ : ℝ) (u : Angles N) : ℝ :=
  pairProduct (fun i j => |u i - u j| ^ β) *
    ∏ j, (1 + (u j)^2) ^ (-(δ + β * ((N : ℝ) - 1) / 2 + 1))

/-- The position-independent factor in the exact finite Cayley change of variables. -/
noncomputable def cayleyHuaPickrellFactor (β δ : ℝ) (N : ℕ) : ℝ :=
  ((2 : ℝ) ^ (2 * δ + β * ((N : ℝ) - 1) / 2 + 1)) ^ N

theorem cayleyHuaPickrellFactor_pos (β δ : ℝ) (N : ℕ) :
    0 < cayleyHuaPickrellFactor β δ N := by
  unfold cayleyHuaPickrellFactor
  positivity

theorem cayleyHuaPickrellWeight_nonneg {N : ℕ} (β δ : ℝ) (u : Angles N) :
    0 ≤ cayleyHuaPickrellWeight β δ u :=
  mul_nonneg
    (pairProduct_nonneg fun _ _ _ => Real.rpow_nonneg (abs_nonneg _) β)
    (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _)

theorem jacobiWeight_cayleyAngle_mul_jacobian {N : ℕ} (β δ : ℝ) (u : Angles N) :
    jacobiWeight β δ (fun j => cayleyAngle (u j)) * (∏ j, 2 / (1 + (u j)^2)) =
      cayleyHuaPickrellFactor β δ N * cayleyHuaPickrellWeight β δ u := by
  cases N with
  | zero => simp [jacobiWeight, circularWeight, characteristic, pairProduct,
      cayleyHuaPickrellWeight, cayleyHuaPickrellFactor]
  | succ n =>
      have hWeight : circularWeight β (fun j => cayleyAngle (u j)) =
          pairProduct (fun i j => |u i - u j| ^ β) *
            ∏ j, ((2 / (1 + (u j)^2)) ^ (β / 2)) ^ n := by
        unfold circularWeight
        simp only [cayleyChord_rpow]
        rw [pairProduct_mul_local, pairProduct_endpoint_factors, Nat.add_sub_cancel]
      have hOneBody : ‖characteristic (fun j => cayleyAngle (u j)) 1‖ ^ (2 * δ) =
          ∏ j, (2 : ℝ) ^ (2 * δ) * (1 + (u j)^2) ^ (-δ) := by
        simp only [characteristic, one_mul, norm_prod]
        rw [prod_rpow_nonneg _ _ (fun _ _ => norm_nonneg _) _]
        apply Finset.prod_congr rfl
        intro i _
        have h := norm_sub_unitPoint 0 (cayleyAngle (u i))
        rw [unitPoint_zero, one_mul, norm_sub_rev] at h
        rw [← h, norm_sub_rev (unitPoint (cayleyAngle (u i))) 1, cayleyOneBody_rpow]
      rw [jacobiWeight, hWeight, hOneBody, cayleyHuaPickrellWeight, cayleyHuaPickrellFactor,
        Nat.cast_succ, add_sub_cancel_right]
      let v := pairProduct (fun i j => |u i - u j| ^ β)
      let c : ℝ := 2 ^ (2 * δ + β * (n : ℝ) / 2 + 1)
      change v * _ * _ * _ = c ^ (n + 1) * (v * _)
      rw [show c ^ (n+1) = ∏ _ : Fin (n+1), c by simp]
      rw [mul_comm (∏ _ : Fin (n+1), c) (v * _), mul_assoc, mul_assoc, mul_assoc,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      let d : ℝ := 1 + (u i)^2
      have hd : 0 < d := by unfold d; positivity
      change ((2 / d) ^ (β / 2)) ^ n * (2 ^ (2 * δ) * d ^ (-δ) * (2 / d)) =
        d ^ (-(δ + β * (n : ℝ) / 2 + 1)) * c
      rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (2 : ℝ) / d),
        show β / 2 * (n : ℝ) = (n : ℝ) * (β / 2) by ring,
        Real.div_rpow (by norm_num) hd.le]
      rw [show (2 : ℝ) / d = 2 ^ (1 : ℝ) * d ^ (-(1 : ℝ)) by
        rw [Real.rpow_neg hd.le, Real.rpow_one, Real.rpow_one, div_eq_mul_inv]]
      rw [div_eq_mul_inv, ← Real.rpow_neg hd.le]
      unfold c
      rw [show (2 : ℝ) ^ ((n : ℝ) * (β / 2)) * d ^ (-((n : ℝ) * (β / 2))) *
          ((2 : ℝ) ^ (2 * δ) * d ^ (-δ) * (2 ^ (1 : ℝ) * d ^ (-(1 : ℝ)))) =
          (2 ^ (2 * δ) * 2 ^ ((n : ℝ) * (β / 2)) * 2 ^ (1 : ℝ)) *
            (d ^ (-δ) * d ^ (-((n : ℝ) * (β / 2))) * d ^ (-(1 : ℝ))) by ac_rfl]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add hd, ← Real.rpow_add hd, mul_comm]
      congr 2 <;> ring

end SineBetaMom

end
