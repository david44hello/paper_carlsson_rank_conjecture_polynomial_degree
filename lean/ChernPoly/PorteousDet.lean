-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ChernPoly.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ChernPoly

/-! # Section 5: Pascal–Vandermonde Porteous Determinant (Lemma 5.3) and `p`-Independent Bound (Theorem 5.4)

Complete unconditional formalization of:
1. **Lemma 5.3 (`porteous:det`):** For all integers `1 ≤ v ≤ a_1` and `u ≥ 1`,
   `C(a_1, u, v) = det(binom(a_1, v + j - i))_{1 ≤ i, j ≤ u}`
   equals `∏_{i=1}^u ((a_1 + i - 1)! (i - 1)!) / ((v + i - 1)! (a_1 - v + i - 1)!) ≥ 1`,
   with `C(a_1, u, a_1) = 1`.
2. **Theorem 5.4 (`porteous:sum`):** Exact `p`-scaling determinant identity
   `det(binom(a_1, v + j - i) p^{v + j - i}) = p^{u v} C(a_1, u, v)`, divisibility
   `d_0 ∣ C(a_1, u, v)` for `p ∤ d_0`, and the `p`-independent threshold forcing
   `a_1 + a_2 = β_max ≤ t_{V_2} ≤ B`.
3. Concrete compiled non-vacuous witnesses.
-/

/-! ## Part 1: Integer binomial helper and Pascal column-addition sweeps -/

/-- Extended integer binomial coefficient `binom(m, t)` equal to `0` for `t < 0` or `t > m`. -/
def chooseInt (m : ℕ) (t : ℤ) : ℤ :=
  if 0 ≤ t then (m.choose t.toNat : ℤ) else 0

lemma chooseInt_pascal (m : ℕ) (t : ℤ) :
    chooseInt m t + chooseInt m (t - 1) = chooseInt (m + 1) t := by
  unfold chooseInt
  by_cases ht : 0 ≤ t
  · by_cases ht0 : t = 0
    · subst ht0; simp
    · have ht1 : 0 ≤ t - 1 := by omega
      rw [if_pos ht, if_pos ht1, if_pos ht]
      have hsub : (t - 1).toNat + 1 = t.toNat := by omega
      rw [← hsub, Nat.choose_succ_succ, Nat.cast_add, add_comm]
  · have ht1 : ¬ (0 ≤ t - 1) := by omega
    rw [if_neg ht, if_neg ht1, if_neg ht, add_zero]

/-- Matrix after `r` Pascal column-addition sweeps in the proof of Lemma 5.3:
column `j ≤ r` has upper parameter `a₁ + j`, while column `j > r` has upper parameter `a₁ + r`. -/
def sweepMatrix (a₁ u v r : ℕ) : Matrix (Fin u) (Fin u) ℤ :=
  Matrix.of fun i j =>
    chooseInt (a₁ + min j.val r) ((v : ℤ) + (j.val : ℤ) - (i.val : ℤ))

lemma sweepMatrix_zero (a₁ u v : ℕ) :
    sweepMatrix a₁ u v 0 = porteousBinomMatrix a₁ u v := by
  ext i j
  simp [sweepMatrix, porteousBinomMatrix, chooseInt]

/-- Intermediate matrix during sweep `r → r + 1`: columns `j ≥ k` have already been updated
from `a₁ + r` to `a₁ + r + 1`, while columns `r < j < k` still have `a₁ + r`. -/
private def sweepStepMatrix (a₁ u v r k : ℕ) : Matrix (Fin u) (Fin u) ℤ :=
  Matrix.of fun i j =>
    if j.val ≤ r then chooseInt (a₁ + j.val) ((v : ℤ) + (j.val : ℤ) - (i.val : ℤ))
    else if k ≤ j.val then chooseInt (a₁ + r + 1) ((v : ℤ) + (j.val : ℤ) - (i.val : ℤ))
    else chooseInt (a₁ + r) ((v : ℤ) + (j.val : ℤ) - (i.val : ℤ))

private lemma sweepStepMatrix_det_step (a₁ u v r k : ℕ) (hrk : r < k) (hku : k < u) :
    (sweepStepMatrix a₁ u v r k).det = (sweepStepMatrix a₁ u v r (k + 1)).det := by
  let jk : Fin u := ⟨k, hku⟩
  let jp : Fin u := ⟨k - 1, by omega⟩
  have hne : jp ≠ jk := by intro h; have := congrArg Fin.val h; dsimp [jp, jk] at this; omega
  have heq : sweepStepMatrix a₁ u v r k =
      (sweepStepMatrix a₁ u v r (k + 1)).updateCol jk
        (fun i => sweepStepMatrix a₁ u v r (k + 1) i jk + sweepStepMatrix a₁ u v r (k + 1) i jp) := by
    ext i j
    by_cases hj : j = jk
    · subst hj
      simp only [Matrix.updateCol_self, sweepStepMatrix, Matrix.of_apply, jk, jp]
      have h1 : ¬ (k ≤ r) := by omega
      have h2 : ¬ (k + 1 ≤ k) := by omega
      have h3 : ¬ (k + 1 ≤ k - 1) := by omega
      rw [if_neg h1, if_pos le_rfl, if_neg h1, if_neg h2]
      by_cases hpr : k - 1 ≤ r
      · have hkr : k - 1 = r := by omega
        rw [if_pos hpr, hkr]
        have hsub : (v : ℤ) + (r : ℤ) - (i.val : ℤ) =
            ((v : ℤ) + (k : ℤ) - (i.val : ℤ)) - 1 := by omega
        rw [hsub]
        exact (chooseInt_pascal (a₁ + r) _).symm
      · rw [if_neg hpr, if_neg h3]
        have hsub : (v : ℤ) + ((k - 1 : ℕ) : ℤ) - (i.val : ℤ) =
            ((v : ℤ) + (k : ℤ) - (i.val : ℤ)) - 1 := by omega
        rw [hsub]
        exact (chooseInt_pascal (a₁ + r) _).symm
    · rw [Matrix.updateCol_ne hj]
      simp only [sweepStepMatrix, Matrix.of_apply]
      have hjv : j.val ≠ k := fun h => hj (Fin.ext h)
      by_cases h1 : j.val ≤ r
      · simp [h1]
      · have hiff : (k ≤ j.val) ↔ (k + 1 ≤ j.val) := by omega
        simp [h1, hiff]
  rw [heq]
  have hsmul : (fun i => sweepStepMatrix a₁ u v r (k + 1) i jk + sweepStepMatrix a₁ u v r (k + 1) i jp) =
      (fun i => sweepStepMatrix a₁ u v r (k + 1) i jk + (1 : ℤ) • sweepStepMatrix a₁ u v r (k + 1) i jp) := by
    ext i; simp
  rw [hsmul]
  exact Matrix.det_updateCol_add_smul_self (sweepStepMatrix a₁ u v r (k + 1)) hne.symm (1 : ℤ)

private lemma sweepMatrix_det_succ (a₁ u v r : ℕ) :
    (sweepMatrix a₁ u v (r + 1)).det = (sweepMatrix a₁ u v r).det := by
  have hstart : sweepStepMatrix a₁ u v r u = sweepMatrix a₁ u v r := by
    ext i j
    simp only [sweepStepMatrix, sweepMatrix, Matrix.of_apply]
    have hju : ¬ (u ≤ j.val) := not_le.mpr j.isLt
    by_cases hjr : j.val ≤ r
    · rw [if_pos hjr, Nat.min_eq_left hjr]
    · rw [if_neg hjr, if_neg hju, Nat.min_eq_right (le_of_not_ge hjr)]
  have hend : sweepStepMatrix a₁ u v r (r + 1) = sweepMatrix a₁ u v (r + 1) := by
    ext i j
    simp only [sweepStepMatrix, sweepMatrix, Matrix.of_apply]
    by_cases hjr : j.val ≤ r
    · rw [if_pos hjr, Nat.min_eq_left (by omega)]
    · rw [if_neg hjr, if_pos (by omega), Nat.min_eq_right (by omega), add_assoc]
  by_cases hru : r + 1 ≤ u
  · rw [← hend, ← hstart]
    -- Show by induction on d = u - k that det (sweepStepMatrix ... k) = det (sweepStepMatrix ... u)
    suffices ∀ d : ℕ, ∀ k : ℕ, r < k → k + d = u →
        (sweepStepMatrix a₁ u v r k).det = (sweepStepMatrix a₁ u v r u).det by
      exact this (u - (r + 1)) (r + 1) (by omega) (by omega)
    intro d
    induction d with
    | zero =>
      intro k _ hk; rw [add_zero] at hk; rw [hk]
    | succ d ih =>
      intro k hrk hkd
      rw [sweepStepMatrix_det_step a₁ u v r k hrk (by omega)]
      exact ih (k + 1) (by omega) (by omega)
  · congr 1
    ext i j
    simp only [sweepMatrix, Matrix.of_apply]
    have h1 : min j.val (r + 1) = j.val := Nat.min_eq_left (by have := j.isLt; omega)
    have h2 : min j.val r = j.val := Nat.min_eq_left (by have := j.isLt; omega)
    rw [h1, h2]

lemma porteousBinomMatrix_det_eq_final (a₁ u v : ℕ) :
    (porteousBinomMatrix a₁ u v).det =
      (Matrix.of fun (i j : Fin u) =>
        chooseInt (a₁ + j.val) ((v : ℤ) + (j.val : ℤ) - (i.val : ℤ))).det := by
  have h : ∀ r : ℕ, (sweepMatrix a₁ u v r).det = (porteousBinomMatrix a₁ u v).det := by
    intro r
    induction r with
    | zero => rw [sweepMatrix_zero]
    | succ r ih => rw [sweepMatrix_det_succ, ih]
  rw [← h u]
  congr 1
  ext i j
  simp [sweepMatrix, Nat.min_eq_left (le_of_lt j.isLt)]

/-! ## Part 2: Factoring rows and columns to a monic polynomial Vandermonde matrix over `ℚ` -/

/-- Falling factorial product `∏_{r=0}^{i-1} (v + j - r)` in `ℚ`. -/
def fallingProdQ (v i j : ℕ) : ℚ :=
  ∏ r ∈ Finset.range i, (((v + j : ℕ) : ℚ) - (r : ℚ))

lemma chooseInt_eq_fact_mul_fallingProdQ {a₁ v i j : ℕ} (hv : 1 ≤ v) (hva : v ≤ a₁) :
    (chooseInt (a₁ + j) ((v : ℤ) + (j : ℤ) - (i : ℤ)) : ℚ) =
      (((a₁ + j).factorial : ℚ) / ((v + j).factorial : ℚ)) *
        (1 / ((a₁ - v + i).factorial : ℚ)) * fallingProdQ v i j := by
  have hfact_pos1 : ((v + j).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfact_pos2 : ((a₁ - v + i).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  by_cases hle : i ≤ v + j
  · have hnn : 0 ≤ (v : ℤ) + (j : ℤ) - (i : ℤ) := by omega
    have htoNat : ((v : ℤ) + (j : ℤ) - (i : ℤ)).toNat = v + j - i := by omega
    simp only [chooseInt, if_pos hnn, htoNat, Int.cast_natCast]
    have hfall : fallingProdQ v i j * ((v + j - i).factorial : ℚ) = ((v + j).factorial : ℚ) := by
      clear hva hnn htoNat hfact_pos1 hfact_pos2 hv
      induction i with
      | zero => simp [fallingProdQ]
      | succ k ih =>
        have hk : k ≤ v + j := by omega
        rw [fallingProdQ, Finset.prod_range_succ, ← fallingProdQ]
        have hstep : ((v + j - k).factorial : ℚ) =
            (((v + j : ℕ) : ℚ) - (k : ℚ)) * ((v + j - (k + 1)).factorial : ℚ) := by
          have hsub : v + j - k = (v + j - (k + 1)) + 1 := by omega
          rw [hsub, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have hcast : (((v + j - (k + 1) : ℕ) : ℚ) + 1) = (((v + j : ℕ) : ℚ) - (k : ℚ)) := by
            have : (v + j - (k + 1) + 1) + k = v + j := by omega
            have hq : (((v + j - (k + 1) : ℕ) : ℚ) + 1) + (k : ℚ) = ((v + j : ℕ) : ℚ) := by
              exact_mod_cast this
            linarith
          rw [hcast]
        calc fallingProdQ v k j * (((v + j : ℕ) : ℚ) - (k : ℚ)) * ((v + j - (k + 1)).factorial : ℚ)
            = fallingProdQ v k j * ((((v + j : ℕ) : ℚ) - (k : ℚ)) * ((v + j - (k + 1)).factorial : ℚ)) := by ring
          _ = fallingProdQ v k j * ((v + j - k).factorial : ℚ) := by rw [← hstep]
          _ = ((v + j).factorial : ℚ) := ih hk
    have hchoose : (((a₁ + j).choose (v + j - i) : ℕ) : ℚ) *
        (((v + j - i).factorial : ℚ) * ((a₁ - v + i).factorial : ℚ)) =
        ((a₁ + j).factorial : ℚ) := by
      have hle_a : v + j - i ≤ a₁ + j := by omega
      have hsub_eq : a₁ + j - (v + j - i) = a₁ - v + i := by omega
      have hnat := Nat.choose_mul_factorial_mul_factorial hle_a
      rw [hsub_eq] at hnat
      have hq : (((a₁ + j).choose (v + j - i) * (v + j - i).factorial * (a₁ - v + i).factorial : ℕ) : ℚ) =
          ((a₁ + j).factorial : ℚ) := by exact_mod_cast hnat
      push_cast at hq
      linarith
    have hfact_pos3 : ((v + j - i).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfall_eq : fallingProdQ v i j = ((v + j).factorial : ℚ) / ((v + j - i).factorial : ℚ) := by
      rw [eq_div_iff hfact_pos3]; exact hfall
    rw [hfall_eq]
    field_simp [hfact_pos1, hfact_pos2, hfact_pos3]
    linarith
  · have hneg : ¬ (0 ≤ (v : ℤ) + (j : ℤ) - (i : ℤ)) := by omega
    simp only [chooseInt, if_neg hneg, Int.cast_zero]
    have hfall0 : fallingProdQ v i j = 0 := by
      unfold fallingProdQ
      refine Finset.prod_eq_zero (i := v + j) (Finset.mem_range.mpr (by omega)) ?_
      simp
    rw [hfall0, mul_zero]

/-- The monic polynomial `∏_{r=0}^{i-1} (X + v - r) ∈ ℚ[X]` of degree `i`. -/
private def fallingPolyQ (v i : ℕ) : Polynomial ℚ :=
  ∏ r ∈ Finset.range i, (Polynomial.X + Polynomial.C ((v : ℚ) - (r : ℚ)))

private lemma fallingPolyQ_monic (v i : ℕ) :
    (fallingPolyQ v i).Monic ∧ (fallingPolyQ v i).natDegree = i := by
  induction i with
  | zero => simp [fallingPolyQ]
  | succ k ih =>
    rw [fallingPolyQ, Finset.prod_range_succ, ← fallingPolyQ]
    have hlin : (Polynomial.X + Polynomial.C ((v : ℚ) - (k : ℚ))).Monic :=
      Polynomial.monic_X_add_C _
    refine ⟨ih.1.mul hlin, ?_⟩
    rw [Polynomial.natDegree_mul ih.1.ne_zero hlin.ne_zero, ih.2, Polynomial.natDegree_X_add_C]

private lemma fallingPolyQ_eval (v i j : ℕ) :
    (fallingPolyQ v i).eval (j : ℚ) = fallingProdQ v i j := by
  simp only [fallingPolyQ, fallingProdQ, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  refine Finset.prod_congr rfl fun r _ => by push_cast; ring

/-- Determinant of the falling-factorial matrix `(fallingProdQ v i j)_{0 ≤ i, j < u}`
equals `∏_{i : Fin u} (i! : ℚ)`. -/
lemma det_fallingProdQ (v u : ℕ) :
    (Matrix.of fun (i j : Fin u) => fallingProdQ v i.val j.val).det =
      ∏ i : Fin u, ((i.val).factorial : ℚ) := by
  let L : Matrix (Fin u) (Fin u) ℚ :=
    Matrix.of fun i k => (fallingPolyQ v i.val).coeff k.val
  let V : Matrix (Fin u) (Fin u) ℚ :=
    Matrix.transpose (Matrix.vandermonde fun j : Fin u => (j.val : ℚ))
  have hmul : (Matrix.of fun (i j : Fin u) => fallingProdQ v i.val j.val) = L * V := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, L, V, Matrix.transpose_apply,
      Matrix.vandermonde_apply, ← fallingPolyQ_eval]
    rw [Polynomial.eval_eq_sum_range' (n := u) (by
      rw [(fallingPolyQ_monic v i.val).2]; exact i.isLt)]
    rw [← Fin.sum_univ_eq_sum_range]
  have hL_tri : L.BlockTriangular OrderDual.toDual := by
    intro i k hik
    simp only [L, Matrix.of_apply]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [(fallingPolyQ_monic v i.val).2]
    exact hik
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_lowerTriangular L hL_tri]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [L, Matrix.of_apply]
    have hmon := fallingPolyQ_monic v i.val
    have hlc := hmon.1.leadingCoeff
    rwa [Polynomial.leadingCoeff, hmon.2] at hlc
  have hV_det : V.det = ∏ i : Fin u, ((i.val).factorial : ℚ) := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    clear L V hmul hL_tri hL_det
    induction u with
    | zero => simp
    | succ m ih =>
      conv_rhs => rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih]
      -- Split Fin (m + 1) outer product: i = castSucc a, j = castSucc b OR j = last m
      have hsplit : ∀ a : Fin m,
          (∏ j ∈ Finset.Ioi a.castSucc, ((j.val : ℚ) - (a.val : ℚ))) =
            ((m : ℚ) - (a.val : ℚ)) *
            (∏ b ∈ Finset.Ioi a, ((b.val : ℚ) - (a.val : ℚ))) := by
        intro a
        have hIoi : Finset.Ioi a.castSucc =
            insert (Fin.last m) ((Finset.Ioi a).map Fin.castSuccEmb) := by
          ext x
          simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
          constructor
          · intro hx
            by_cases hlast : x = Fin.last m
            · exact Or.inl hlast
            · right
              have hx_ne : x.val ≠ m := fun heq => hlast (Fin.ext heq)
              have hx_lt : x.val < m := by have := x.isLt; omega
              refine ⟨⟨x.val, hx_lt⟩, ?_, Fin.ext rfl⟩
              have ha_lt : a.val < x.val := Fin.lt_def.mp hx
              exact Fin.lt_def.mpr ha_lt
          · rintro (rfl | ⟨b, hb, rfl⟩)
            · exact Fin.castSucc_lt_last a
            · exact Fin.castSucc_lt_castSucc_iff.mpr hb
        have hnot : Fin.last m ∉ (Finset.Ioi a).map Fin.castSuccEmb := by
          simp [Fin.castSucc_ne_last]
        rw [hIoi, Finset.prod_insert hnot, Finset.prod_map]
        rfl
      rw [Fin.prod_univ_castSucc]
      have hlast_empty : Finset.Ioi (Fin.last m) = ∅ := by
        ext x
        simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]
        exact Fin.le_last x
      rw [hlast_empty, Finset.prod_empty, mul_one]
      have hprod_split :
          (∏ a : Fin m, ∏ j ∈ Finset.Ioi a.castSucc, ((j.val : ℚ) - (a.castSucc.val : ℚ))) =
            (∏ a : Fin m, ((m : ℚ) - (a.val : ℚ))) *
            (∏ a : Fin m, ∏ b ∈ Finset.Ioi a, ((b.val : ℚ) - (a.val : ℚ))) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a _ => ?_
        simpa [Fin.val_castSucc] using hsplit a
      rw [hprod_split, mul_comm]
      congr 1
      -- Prove ∏ a : Fin m, (m - a) = m!
      have hfact : (∏ a : Fin m, ((m : ℚ) - (a.val : ℚ))) = ((m.factorial : ℕ) : ℚ) := by
        clear ih hsplit hlast_empty hprod_split
        induction m with
        | zero => simp
        | succ k ihk =>
          rw [Fin.prod_univ_succ, Nat.factorial_succ, Nat.cast_mul]
          simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one]
          congr 1
          rw [← ihk]
          refine Finset.prod_congr rfl fun a _ => by ring
      exact hfact
  rw [hmul, Matrix.det_mul, hL_det, one_mul, hV_det]

/-! ## Part 3: Lemma 5.3 (`porteous:det`) — Exact Product, Positivity, and Boundary Case -/

/-- **Lemma 5.3 (`porteous:det`) — Rational Closed Formula:**
For all integers `1 ≤ v ≤ a_1` and `u ≥ 1`,
`C(a_1, u, v) = ∏_{i : Fin u} ((a_1 + i)! * i!) / ((v + i)! * (a_1 - v + i)!)` in `ℚ`. -/
theorem porteous_det_exact_rat (a₁ u v : ℕ) (hv1 : 1 ≤ v) (hva : v ≤ a₁) :
    (porteousDet a₁ u v : ℚ) =
      ∏ i : Fin u,
        (((a₁ + i.val).factorial * (i.val).factorial : ℕ) : ℚ) /
          (((v + i.val).factorial * (a₁ - v + i.val).factorial : ℕ) : ℚ) := by
  unfold porteousDet
  rw [porteousBinomMatrix_det_eq_final]
  have hmap_det : ((Matrix.of fun (i j : Fin u) =>
        chooseInt (a₁ + j.val) ((v : ℤ) + (j.val : ℤ) - (i.val : ℤ))).det : ℚ) =
      ((Matrix.of fun (i j : Fin u) =>
        chooseInt (a₁ + j.val) ((v : ℤ) + (j.val : ℤ) - (i.val : ℤ))).map (Int.castRingHom ℚ)).det := by
    simpa using (RingHom.map_det (Int.castRingHom ℚ)
      (Matrix.of fun (i j : Fin u) =>
        chooseInt (a₁ + j.val) ((v : ℤ) + (j.val : ℤ) - (i.val : ℤ))))
  rw [hmap_det]
  let rScal : Fin u → ℚ := fun i => 1 / ((a₁ - v + i.val).factorial : ℚ)
  let cScal : Fin u → ℚ := fun j => ((a₁ + j.val).factorial : ℚ) / ((v + j.val).factorial : ℚ)
  let F : Matrix (Fin u) (Fin u) ℚ := Matrix.of fun i j => fallingProdQ v i.val j.val
  have hmat : (Matrix.of fun (i j : Fin u) =>
        chooseInt (a₁ + j.val) ((v : ℤ) + (j.val : ℤ) - (i.val : ℤ))).map (Int.castRingHom ℚ) =
      Matrix.of fun i j => rScal i * (F i j * cScal j) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom, rScal, cScal, F]
    rw [chooseInt_eq_fact_mul_fallingProdQ hv1 hva]
    ring
  rw [hmat]
  have hrow : (Matrix.of fun i j => rScal i * (F i j * cScal j)).det =
      (∏ i : Fin u, rScal i) * (Matrix.of fun i j => F i j * cScal j).det := by
    have : (Matrix.of fun i j => rScal i * (F i j * cScal j)) =
        Matrix.diagonal rScal * (Matrix.of fun i j => F i j * cScal j) := by
      ext i j; simp [Matrix.diagonal_mul]
    rw [this, Matrix.det_mul, Matrix.det_diagonal]
  have hcol : (Matrix.of fun i j => F i j * cScal j).det =
      F.det * (∏ j : Fin u, cScal j) := by
    have : (Matrix.of fun i j => F i j * cScal j) = F * Matrix.diagonal cScal := by
      ext i j; simp [Matrix.mul_diagonal]
    rw [this, Matrix.det_mul, Matrix.det_diagonal]
  rw [hrow, hcol, det_fallingProdQ]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [rScal, cScal, Nat.cast_mul]
  ring

/-- **Lemma 5.3 (`porteous:det`) — Complete Package (Cleared Integer Identity, Positivity, `v = a_1`):**
For all integers `1 ≤ v ≤ a_1` and `u ≥ 1`:
1. `C(a_1, u, v) * ∏_{i : Fin u} ((v + i)! * (a_1 - v + i)!) = ∏_{i : Fin u} ((a_1 + i)! * i!)`;
2. `1 ≤ C(a_1, u, v)` (in `ℤ`, and `(porteousDetNat a_1 u v : ℤ) = porteousDet a_1 u v`);
3. `C(a_1, u, a_1) = 1`. -/
theorem porteous_det_complete (a₁ u v : ℕ) (hv1 : 1 ≤ v) (hva : v ≤ a₁) :
    (porteousDet a₁ u v) * (∏ i : Fin u, (((v + i.val).factorial * (a₁ - v + i.val).factorial : ℕ) : ℤ)) =
      ∏ i : Fin u, (((a₁ + i.val).factorial * (i.val).factorial : ℕ) : ℤ) ∧
    1 ≤ porteousDet a₁ u v ∧
    (v = a₁ → porteousDet a₁ u v = 1) := by
  have hrat := porteous_det_exact_rat a₁ u v hv1 hva
  have hden_ne : (∏ i : Fin u, (((v + i.val).factorial * (a₁ - v + i.val).factorial : ℕ) : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ =>
      Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  have hclear_q : (porteousDet a₁ u v : ℚ) *
      (∏ i : Fin u, (((v + i.val).factorial * (a₁ - v + i.val).factorial : ℕ) : ℚ)) =
      ∏ i : Fin u, (((a₁ + i.val).factorial * (i.val).factorial : ℕ) : ℚ) := by
    rw [hrat, Finset.prod_div_distrib, div_mul_cancel₀ _ hden_ne]
  have hclear_z : (porteousDet a₁ u v) *
      (∏ i : Fin u, (((v + i.val).factorial * (a₁ - v + i.val).factorial : ℕ) : ℤ)) =
      ∏ i : Fin u, (((a₁ + i.val).factorial * (i.val).factorial : ℕ) : ℤ) := by
    exact_mod_cast hclear_q
  have hge1_q : (1 : ℚ) ≤ (porteousDet a₁ u v : ℚ) := by
    rw [hrat]
    have hprod_ge1 : ∀ s : Finset (Fin u),
        (∀ i ∈ s, (1 : ℚ) ≤ (((a₁ + i.val).factorial * (i.val).factorial : ℕ) : ℚ) /
          (((v + i.val).factorial * (a₁ - v + i.val).factorial : ℕ) : ℚ)) →
        (1 : ℚ) ≤ ∏ i ∈ s, (((a₁ + i.val).factorial * (i.val).factorial : ℕ) : ℚ) /
          (((v + i.val).factorial * (a₁ - v + i.val).factorial : ℕ) : ℚ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert x t hx ih =>
        intro hall
        rw [Finset.prod_insert hx]
        have h1 := hall x (Finset.mem_insert_self x t)
        have h2 := ih fun i hi => hall i (Finset.mem_insert_of_mem hi)
        nlinarith
    refine hprod_ge1 Finset.univ fun i _ => ?_
    have hden_pos : (0 : ℚ) < (((v + i.val).factorial * (a₁ - v + i.val).factorial : ℕ) : ℚ) :=
      Nat.cast_pos.mpr (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    rw [one_le_div hden_pos]
    have hch_v : (v + i.val).choose v ≤ (a₁ + i.val).choose v :=
      Nat.choose_le_choose v (by omega)
    have hv_id : (v + i.val).choose v * v.factorial * i.val.factorial = (v + i.val).factorial := by
      simpa [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (show v ≤ v + i.val by omega)
    have ha_id : (a₁ + i.val).choose v * v.factorial * (a₁ - v + i.val).factorial =
        (a₁ + i.val).factorial := by
      have hsub : a₁ + i.val - v = a₁ - v + i.val := by omega
      have := Nat.choose_mul_factorial_mul_factorial (show v ≤ a₁ + i.val by omega)
      rwa [hsub] at this
    have hnat_le : (v + i.val).factorial * (a₁ - v + i.val).factorial ≤
        (a₁ + i.val).factorial * i.val.factorial := by
      have hmul : (v + i.val).choose v * v.factorial * i.val.factorial * (a₁ - v + i.val).factorial ≤
          (a₁ + i.val).choose v * v.factorial * (a₁ - v + i.val).factorial * i.val.factorial := by
        have hstep := Nat.mul_le_mul_right (v.factorial * i.val.factorial * (a₁ - v + i.val).factorial) hch_v
        linarith [hstep]
      rw [hv_id, ha_id] at hmul
      exact hmul
    exact_mod_cast hnat_le
  have hge1 : 1 ≤ porteousDet a₁ u v := by exact_mod_cast hge1_q
  refine ⟨hclear_z, hge1, fun hveq => ?_⟩
  subst hveq
  have hq1 : (porteousDet v u v : ℚ) = 1 := by
    rw [hrat]
    refine Finset.prod_eq_one fun i _ => ?_
    have hsub : v - v + i.val = i.val := by omega
    rw [hsub]
    exact div_self (Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)))
  exact_mod_cast hq1

lemma porteousDetNat_cast (a₁ u v : ℕ) (hv1 : 1 ≤ v) (hva : v ≤ a₁) :
    (porteousDetNat a₁ u v : ℤ) = porteousDet a₁ u v := by
  have hpos := (porteous_det_complete a₁ u v hv1 hva).2.1
  unfold porteousDetNat
  omega

/-! ## Part 4: Theorem 5.4 (`porteous:sum`) — Scaled Porteous Determinant and `p`-Independent Bound -/

/-- Exact `p`-scaling identity for the Porteous determinant matrix:
`det(binom(a_1, v + j - i) p^{v + j - i})_{0 ≤ i, j < u} = p^{u v} C(a_1, u, v)`. -/
theorem porteous_scaled_det (a₁ u v p : ℕ) (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) :
    (porteousScaledMatrix a₁ u v p).det = (p : ℤ) ^ (u * v) * porteousDet a₁ u v := by
  by_cases hp0 : p = 0
  · subst hp0
    have hpow : (0 : ℤ) ^ (u * v) = 0 := zero_pow (Nat.mul_ne_zero (by omega) (by omega))
    rw [Nat.cast_zero, hpow, zero_mul]
    -- When p = 0 and v ≥ 1, every entry in row 0 has m = v + j ≥ 1, so row 0 is identically 0!
    have hrow0 : ∀ j : Fin u, porteousScaledMatrix a₁ u v 0 ⟨0, by omega⟩ j = 0 := by
      intro j
      simp only [porteousScaledMatrix, Matrix.of_apply, Nat.cast_zero]
      have hm : 0 ≤ (v : ℤ) + (j.val : ℤ) - 0 := by omega
      have hpos : 0 < ((v : ℤ) + (j.val : ℤ) - 0).toNat := by omega
      rw [if_pos hm, zero_pow (by omega), mul_zero]
    exact Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ hrow0
  · have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
    suffices ((porteousScaledMatrix a₁ u v p).det : ℚ) =
        ((p : ℚ) ^ (u * v)) * (porteousDet a₁ u v : ℚ) by
      exact_mod_cast this
    have hmap1 : ((porteousScaledMatrix a₁ u v p).det : ℚ) =
        ((porteousScaledMatrix a₁ u v p).map (Int.castRingHom ℚ)).det := by
      simpa using (RingHom.map_det (Int.castRingHom ℚ) (porteousScaledMatrix a₁ u v p))
    have hmap2 : (porteousDet a₁ u v : ℚ) =
        ((porteousBinomMatrix a₁ u v).map (Int.castRingHom ℚ)).det := by
      simpa [porteousDet] using (RingHom.map_det (Int.castRingHom ℚ) (porteousBinomMatrix a₁ u v))
    rw [hmap1, hmap2]
    let rScal : Fin u → ℚ := fun i => ((p : ℚ) ^ i.val)⁻¹
    let cScal : Fin u → ℚ := fun j => (p : ℚ) ^ (v + j.val)
    have hmat : (porteousScaledMatrix a₁ u v p).map (Int.castRingHom ℚ) =
        Matrix.diagonal rScal *
          ((porteousBinomMatrix a₁ u v).map (Int.castRingHom ℚ)) *
          Matrix.diagonal cScal := by
      ext i j
      simp only [Matrix.map_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        porteousScaledMatrix, porteousBinomMatrix, Matrix.of_apply, Int.coe_castRingHom,
        rScal, cScal]
      by_cases hm : 0 ≤ (v : ℤ) + (j.val : ℤ) - (i.val : ℤ)
      · rw [if_pos hm, if_pos hm]
        have htoNat : ((v : ℤ) + (j.val : ℤ) - (i.val : ℤ)).toNat + i.val = v + j.val := by omega
        push_cast
        have hpow_eq : (p : ℚ) ^ (((v : ℤ) + (j.val : ℤ) - (i.val : ℤ)).toNat) *
            (p : ℚ) ^ i.val = (p : ℚ) ^ (v + j.val) := by
          rw [← pow_add, htoNat]
        field_simp [hpq]
        linarith [congrArg (fun x => ((a₁.choose ((v : ℤ) + (j.val : ℤ) - (i.val : ℤ)).toNat : ℕ) : ℚ) * x) hpow_eq]
      · rw [if_neg hm, if_neg hm]; simp
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    have hprod : (∏ i : Fin u, rScal i) * (∏ j : Fin u, cScal j) = (p : ℚ) ^ (u * v) := by
      rw [← Finset.prod_mul_distrib]
      have hterm : ∀ i : Fin u, rScal i * cScal i = (p : ℚ) ^ v := by
        intro i
        simp only [rScal, cScal, pow_add]
        field_simp [hpq]
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    calc (∏ i : Fin u, rScal i) * ((porteousBinomMatrix a₁ u v).map (Int.castRingHom ℚ)).det *
          (∏ j : Fin u, cScal j)
        = ((∏ i : Fin u, rScal i) * (∏ j : Fin u, cScal j)) *
            ((porteousBinomMatrix a₁ u v).map (Int.castRingHom ℚ)).det := by ring
      _ = (p : ℚ) ^ (u * v) * ((porteousBinomMatrix a₁ u v).map (Int.castRingHom ℚ)).det := by
            rw [hprod]

/-- **Theorem 5.4 (`porteous:sum`) — Universal `p`-Independent Porteous Obstruction:**
1. If `p` is prime, `p ∤ d_0`, `1 ≤ v ≤ a_1`, `1 ≤ u`, and `p d_0 ∣ det(porteousScaledMatrix a_1 u v p)`,
   then `d_0 ∣ C(a_1, u, v)` and `d_0 ≤ C(a_1, u, v)`.
2. Moreover, if `1 ≤ a_1 ≤ B`, `a_2 ≤ B`, `β_max ≤ B`, `k_0 = a_1 + a_2 - β_max ≥ 1`,
   `a_1 ≤ β_max`, `a_2 ≤ β_max`, `u = a_2 - k_0 + 1`, `v = a_1 - k_0 + 1`, then:
   - `u = β_max - a_1 + 1 ≤ B - a_1 + 1`,
   - `u * v ≤ (B + 1)^2 / 4`,
   - and if `n > 2 * porteousMaxThreshold B` (so `d_0 = (n + 1)/2 > porteousMaxThreshold B`),
     the Porteous divisibility yields a contradiction (`False`), forcing `a_1 + a_2 = β_max ≤ B`. -/
theorem porteous_sum_obstruction (p n B a₁ a₂ β_max : ℕ) [Fact p.Prime]
    (_hn_odd : n % 2 = 1) (hp_ndvd : ¬ (p ∣ (n + 1) / 2))
    (ha₁1 : 1 ≤ a₁) (ha₁B : a₁ ≤ B) (hβB : β_max ≤ B)
    (ha₁β : a₁ ≤ β_max) (ha₂β : a₂ ≤ β_max)
    (hk₀ : 1 ≤ a₁ + a₂ - β_max)
    (hport : ((p * ((n + 1) / 2) : ℕ) : ℤ) ∣
      (porteousScaledMatrix a₁ (a₂ - (a₁ + a₂ - β_max) + 1)
        (a₁ - (a₁ + a₂ - β_max) + 1) p).det) :
    let d₀ := (n + 1) / 2
    let k₀ := a₁ + a₂ - β_max
    let u := a₂ - k₀ + 1
    let v := a₁ - k₀ + 1
    (d₀ : ℤ) ∣ porteousDet a₁ u v ∧
    u = β_max - a₁ + 1 ∧
    u ≤ B - a₁ + 1 ∧
    u * v ≤ (B + 1) ^ 2 / 4 ∧
    (2 * porteousMaxThreshold B < n → False) := by
  intro d₀ k₀ u v
  have hp : p.Prime := Fact.out
  have hk₀_le_a₁ : k₀ ≤ a₁ := by omega
  have hk₀_le_a₂ : k₀ ≤ a₂ := by omega
  have hu1 : 1 ≤ u := by omega
  have hv1 : 1 ≤ v := by omega
  have hva₁ : v ≤ a₁ := by omega
  have hu_eq : u = β_max - a₁ + 1 := by omega
  have hu_le : u ≤ B - a₁ + 1 := by omega
  have huv_le : u * v ≤ (B + 1) ^ 2 / 4 := by
    have h1 : u * v ≤ a₁ * (B - a₁ + 1) := by
      calc u * v ≤ (B - a₁ + 1) * a₁ := Nat.mul_le_mul hu_le hva₁
        _ = a₁ * (B - a₁ + 1) := mul_comm _ _
    have h2 : 4 * (a₁ * (B - a₁ + 1)) ≤ (B + 1) ^ 2 := by
      have hcast : (a₁ : ℤ) * ((B - a₁ + 1 : ℕ) : ℤ) = (a₁ : ℤ) * ((B : ℤ) + 1 - a₁) := by
        have : ((B - a₁ + 1 : ℕ) : ℤ) = (B : ℤ) + 1 - a₁ := by omega
        rw [this]
      have hsq : 4 * ((a₁ : ℤ) * ((B : ℤ) + 1 - a₁)) ≤ ((B : ℤ) + 1) ^ 2 := by
        nlinarith [sq_nonneg ((B : ℤ) + 1 - 2 * a₁)]
      exact_mod_cast (hcast ▸ hsq)
    omega
  rw [porteous_scaled_det a₁ u v p hu1 hv1] at hport
  have hdvd_d₀ : (d₀ : ℤ) ∣ porteousDet a₁ u v := by
    have h1 : (d₀ : ℤ) ∣ (p : ℤ) ^ (u * v) * porteousDet a₁ u v :=
      dvd_trans (by push_cast; exact dvd_mul_left _ _) hport
    have hcop : IsCoprime (d₀ : ℤ) ((p : ℤ) ^ (u * v)) := by
      have hnat : Nat.Coprime d₀ (p ^ (u * v)) :=
        (hp.coprime_iff_not_dvd.mpr hp_ndvd).symm.pow_right (u * v)
      simpa using (hnat.isCoprime : IsCoprime (d₀ : ℤ) ((p ^ (u * v) : ℕ) : ℤ))
    exact hcop.dvd_of_dvd_mul_left h1
  refine ⟨hdvd_d₀, hu_eq, hu_le, huv_le, fun hn_big => ?_⟩
  have hpos := (porteous_det_complete a₁ u v hv1 hva₁).2.1
  have hd₀_le : d₀ ≤ porteousDetNat a₁ u v := by
    have hnat_dvd : d₀ ∣ porteousDetNat a₁ u v := by
      rw [← Int.ofNat_dvd, porteousDetNat_cast a₁ u v hv1 hva₁]
      exact hdvd_d₀
    exact Nat.le_of_dvd (by unfold porteousDetNat; omega) hnat_dvd
  have hle_max : porteousDetNat a₁ u v ≤ porteousMaxThreshold B := by
    unfold porteousMaxThreshold
    have h1 : porteousDetNat a₁ u (a₁ - k₀ + 1) ≤
        (Finset.Icc 1 (B - a₁ + 1)).sup (fun u' => porteousDetNat a₁ u' (a₁ - k₀ + 1)) :=
      Finset.le_sup (f := fun u' => porteousDetNat a₁ u' (a₁ - k₀ + 1))
        (Finset.mem_Icc.mpr ⟨hu1, hu_le⟩)
    have h2 : (Finset.Icc 1 (B - a₁ + 1)).sup (fun u' => porteousDetNat a₁ u' (a₁ - k₀ + 1)) ≤
        (Finset.Icc 1 a₁).sup (fun k' =>
          (Finset.Icc 1 (B - a₁ + 1)).sup (fun u' => porteousDetNat a₁ u' (a₁ - k' + 1))) :=
      Finset.le_sup (f := fun k' =>
          (Finset.Icc 1 (B - a₁ + 1)).sup (fun u' => porteousDetNat a₁ u' (a₁ - k' + 1)))
        (Finset.mem_Icc.mpr ⟨hk₀, hk₀_le_a₁⟩)
    have h3 : (Finset.Icc 1 a₁).sup (fun k' =>
          (Finset.Icc 1 (B - a₁ + 1)).sup (fun u' => porteousDetNat a₁ u' (a₁ - k' + 1))) ≤
        (Finset.Icc 1 B).sup (fun a' => (Finset.Icc 1 a').sup (fun k' =>
          (Finset.Icc 1 (B - a' + 1)).sup (fun u' => porteousDetNat a' u' (a' - k' + 1)))) :=
      Finset.le_sup (f := fun a' => (Finset.Icc 1 a').sup (fun k' =>
          (Finset.Icc 1 (B - a' + 1)).sup (fun u' => porteousDetNat a' u' (a' - k' + 1))))
        (Finset.mem_Icc.mpr ⟨ha₁1, ha₁B⟩)
    exact le_trans h1 (le_trans h2 h3)
  omega

/-! ## Part 5: Concrete compiled non-vacuous witnesses -/

/-- Non-vacuous witness for Lemma 5.3 (`porteous:det`):
`C(3, 2, 1) = det [[3, 3], [1, 3]] = 6` and `C(3, 2, 3) = 1`. -/
theorem porteous_det_witness :
    porteousDet 3 2 1 = 6 ∧ porteousDet 3 2 3 = 1 := by
  have h1 := (porteous_det_complete 3 2 1 (by decide) (by decide)).1
  have h2 := (porteous_det_complete 3 2 3 (by decide) (by decide)).2.2 rfl
  norm_num [Fin.prod_univ_two, Nat.factorial] at h1
  exact ⟨by omega, h2⟩

end ChernPoly
