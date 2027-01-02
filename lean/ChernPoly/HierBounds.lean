-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ChernPoly.Defs
public import ChernPoly.PorteousDet
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ChernPoly

/-! # Section 5–6: Strict Eagon–Northcott Jump (Theorem 5.2), Localized Top-Chern Pushforward (Theorem 6.1), and Hierarchical Polynomial-in-`p` Elimination (Theorem 6.2 & Remark 6.3)

Formalizes the complete algebraic and combinatorial core of:
1. **Theorem 5.2 (`strict:en`):** Picard-group divisibility contradiction `p d_0 ∣ (a_1 + b')`
   forcing `d_0 ≤ B - 1` (contradicting `n ≥ 2B - 1`), and `c = 1` bound.
2. **Theorem 6.1 (`j0:chern`):** Exact truncated negative-binomial identity
   `(1 - X)^{a_1} ∑_{j=0}^k binom(a_1 + j - 1, j) X^j ≡ 1 (mod X^{k+1})`, exact upper/lower
   bounds `binom(a_1 + k - 1, k) ≤ M_{a_1, k} ≤ S(t, a_1, k, p)`, `k = 1` refinement
   `M_{a_1, 1} = a_1 + N_1 ≤ t p - a_2`, and divisibility bounds `d_0 ≤ S(t, a_1, k, p)` (Part a)
   and `d_0 ≤ ⌊S(t, a_1, k, p) / p⌋` (Part b).
3. **Theorem 6.2 (`hier:elim`):** All three exhaustive cases of Part (b) (height bounds, index
   bounds, and contradictions against `d_0 > D_hier(B, m, p)`), plus the linear-in-`p`
   specialization Part (a) (`m = 1`, `B ≥ 3`: `D_hier(B, 1, p) ≤ binom(B, 2) p`,
   `R_hier(B, 1) = 3B + 2 + 2⌊B^2/4⌋`, and `B = 3`: `n ≥ 6p + 1, r ≥ 15`).
4. **Remark 6.3 (`hier:compare`):** Exact numerical evaluation at `B = 6, p = 11`:
   `D_hier(6, 0, 11) = 5`, `D_hier(6, 1, 11) = 141`, `D_hier(6, 2, 11) = 1960`,
   `D_hier(6, 3, 11) = 21561`.
-/

/-! ## Part 1: Theorem 5.2 (`strict:en`) — Picard-divisibility contradiction and height bounds -/

/-- **Theorem 5.2 (`strict:en`) — Strict Eagon–Northcott Jump Algebraic Core:**
1. **(Part a, `c ≥ 2`):** If `p ≥ 2`, odd `n ≥ 2B - 1`, `d_0 = (n + 1)/2`, `t ≤ B`, `a_1 + a_2 = t`,
   `1 ≤ a_1`, `1 ≤ a_2`, `b' ≤ t * (p - 1)`, then `¬ (p * d_0 ∣ a_1 + b')`
   (contradicting `𝒪_{Ω_2}(a_1 + b') ≅ 𝒪_{Ω_2}` in `Pic(Ω_2) = ℤ / (p d_0) ℤ`).
2. **(Height bound):** `r ≥ c + 2⌊(B - c + 1)^2/4⌋ + 2⌊B^2/4⌋ + 2B + 1` and
   `s_2 ≤ ⌊(B - c + 1)^2/4⌋ + ⌊B^2/4⌋` imply `r - c - 2 s_2 ≥ 2B + 1`.
3. **(Part b, `c = 1`, no `a_2 ≥ 1` or `a_1 + a_2 = t` assumed):** If odd `n ≥ 2B + 1` and `t ≤ B`,
   then `¬ ((n + 1) / 2 ≤ t)`. -/
theorem strict_en_picard_contradiction (p n B t c s₂ r : ℕ)
    (hp : 2 ≤ p) (_hn_odd : n % 2 = 1) (htB : t ≤ B) (_hcB : c ≤ B) :
    (∀ a₁ a₂ b' : ℕ, a₁ + a₂ = t → 1 ≤ a₁ → 1 ≤ a₂ → b' ≤ t * (p - 1) →
      2 * B - 1 ≤ n → ¬ (p * ((n + 1) / 2) ∣ a₁ + b')) ∧
    (c + 2 * ((B - c + 1) ^ 2 / 4) + 2 * (B ^ 2 / 4) + 2 * B + 1 ≤ r →
      s₂ ≤ (B - c + 1) ^ 2 / 4 + B ^ 2 / 4 →
      2 * B + 1 ≤ r - c - 2 * s₂) ∧
    (2 * B + 1 ≤ n → ¬ ((n + 1) / 2 ≤ t)) := by
  refine ⟨fun a₁ a₂ b' hsum ha₁ ha₂ hb' hn hdvd => ?_, fun hr hs₂ => by omega, fun hn hle => by omega⟩
  have hpos : 1 ≤ a₁ + b' := by omega
  have hlt : a₁ + b' < t * p := by
    have hmul : t * (p - 1) + t = t * p := by
      cases p with
      | zero => omega
      | succ k => simp [Nat.mul_succ]
    omega
  rcases hdvd with ⟨q, hq⟩
  have hq_pos : 1 ≤ q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq
    omega
  have hd₀_ge : B ≤ (n + 1) / 2 := by omega
  have hge_tp : t * p ≤ p * ((n + 1) / 2) * q := by
    calc t * p = p * t := mul_comm t p
      _ ≤ p * ((n + 1) / 2) := Nat.mul_le_mul_left p (le_trans htB hd₀_ge)
      _ = p * ((n + 1) / 2) * 1 := (mul_one _).symm
      _ ≤ p * ((n + 1) / 2) * q := Nat.mul_le_mul_left _ hq_pos
  omega

/-! ## Part 2: Theorem 6.1 (`j0:chern`) — Negative-binomial expansion and pushforward bounds -/

/-- Hockey-stick identity `∑_{i=0}^j binom(a + i, i) = binom(a + j + 1, j)`. -/
lemma sum_range_choose_add_right (a j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), (a + i).choose i = (a + j + 1).choose j := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1, ← Nat.choose_succ_succ]

lemma negBinomTruncPoly_coeff (a₁ k m : ℕ) :
    (negBinomTruncPoly a₁ k).coeff m =
      if m ≤ k then (((a₁ + m - 1).choose m : ℕ) : ℤ) else 0 := by
  change (Polynomial.lcoeff ℤ m)
    (∑ j ∈ Finset.range (k + 1), Polynomial.C (((a₁ + j - 1).choose j : ℕ) : ℤ) * Polynomial.X ^ j) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m ≤ k
  · rw [if_pos hm, Finset.sum_eq_single m]
    · simp
    · intro j _ hne; simp [hne.symm]
    · intro hnot; rw [Finset.mem_range] at hnot; omega
  · rw [if_neg hm]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp [show m ≠ j by omega]

/-- **Theorem 6.1 (`j0:chern`) — Exact Truncated Negative-Binomial Identity:**
For every `a_1 ≥ 1`, `k : ℕ`, and `m ≤ k`, the `m`-th coefficient of
`(1 - X)^{a_1} · (∑_{j=0}^k binom(a_1 + j - 1, j) X^j)` in `ℤ[X]` equals `1` if `m = 0` and `0` if `1 ≤ m ≤ k`. -/
theorem j0_chern_negbinom_identity (a₁ k : ℕ) (ha₁ : 1 ≤ a₁) :
    ∀ m : ℕ, m ≤ k →
      (((1 - Polynomial.X : Polynomial ℤ) ^ a₁) * negBinomTruncPoly a₁ k).coeff m =
        if m = 0 then 1 else 0 := by
  induction a₁ with
  | zero => omega
  | succ r ih =>
    by_cases hr : r = 0
    · subst hr
      intro m hm
      rw [pow_one, sub_mul, one_mul, Polynomial.coeff_sub, negBinomTruncPoly_coeff]
      cases m with
      | zero => simp [if_pos hm]
      | succ t =>
        rw [if_pos hm, Polynomial.coeff_X_mul, negBinomTruncPoly_coeff, if_pos (by omega)]
        simp
    · have hr1 : 1 ≤ r := by omega
      have hstep : ∀ j : ℕ, j ≤ k →
          ((1 - Polynomial.X : Polynomial ℤ) * negBinomTruncPoly (r + 1) k).coeff j =
            (negBinomTruncPoly r k).coeff j := by
        intro j hj
        rw [sub_mul, one_mul, Polynomial.coeff_sub, negBinomTruncPoly_coeff, negBinomTruncPoly_coeff,
          if_pos hj, if_pos hj]
        cases j with
        | zero => simp
        | succ t =>
          rw [Polynomial.coeff_X_mul, negBinomTruncPoly_coeff, if_pos (by omega)]
          have h1 : r + 1 + (t + 1) - 1 = (r + t) + 1 := by omega
          have h2 : r + 1 + t - 1 = r + t := by omega
          have h3 : r + (t + 1) - 1 = r + t := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ]
          push_cast; ring
      intro m hm
      rw [pow_succ, mul_assoc]
      have heq : (((1 - Polynomial.X : Polynomial ℤ) ^ r) *
            ((1 - Polynomial.X : Polynomial ℤ) * negBinomTruncPoly (r + 1) k)).coeff m =
          (((1 - Polynomial.X : Polynomial ℤ) ^ r) * negBinomTruncPoly r k).coeff m := by
        rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
        refine Finset.sum_congr rfl fun xy hxy => ?_
        rw [Finset.mem_antidiagonal] at hxy
        rw [hstep xy.2 (by omega)]
      rw [heq]
      exact ih hr1 m hm

/-- **Theorem 6.1 (`j0:chern`) — Localized Top-Chern Pushforward Bounds (Parts a & b):**
Let `t ≥ 1`, `a_1 ≥ 1`, `a_1 + a_2 ≤ t`, `k = t - (a_1 + a_2) + 1`, and `N : ℕ → ℕ` with
`N 0 = 1` and `∀ i, 1 ≤ i → i ≤ k → N i ≤ t.choose i * (p - 1)^i`. Then:
1. `binom(a_1 + k - 1, k) ≤ M_{a_1, k} ≤ S(t, a_1, k, p)`;
2. When `k = 1` (i.e. `a_1 + a_2 = t`), `M_{a_1, 1} = a_1 + N 1` and `M_{a_1, 1} ≤ t * p - a_2`
   (for `p ≥ 1`);
3. **(Part a):** If `p` is prime, `p ∤ d_0`, and `p * d_0 ∣ p^{a_1 a_2} * M_{a_1, k}`, then
   `d_0 ∣ M_{a_1, k}` and `d_0 ≤ S(t, a_1, k, p)`;
4. **(Part b, constant-rank `J_0 = Ω_2`):** If `p ≥ 1` and `p * d_0 ∣ M_{a_1, k}` (no `p ∤ d_0` needed),
   then `d_0 ≤ S(t, a_1, k, p) / p`. -/
theorem j0_chern_bounds (p d₀ t a₁ a₂ : ℕ) (N : ℕ → ℕ)
    (hp1 : 1 ≤ p) (ht1 : 1 ≤ t) (ha₁1 : 1 ≤ a₁) (hsum : a₁ + a₂ ≤ t)
    (hN0 : N 0 = 1)
    (hNi : ∀ i : ℕ, 1 ≤ i → i ≤ t - (a₁ + a₂) + 1 → N i ≤ t.choose i * (p - 1) ^ i) :
    let k := t - (a₁ + a₂) + 1
    ((a₁ + k - 1).choose k ≤ M_pushforward a₁ k N ∧
      M_pushforward a₁ k N ≤ S_bound t a₁ k p) ∧
    (a₁ + a₂ = t → M_pushforward a₁ 1 N = a₁ + N 1 ∧ M_pushforward a₁ 1 N ≤ t * p - a₂) ∧
    (p.Prime → ¬ (p ∣ d₀) → p * d₀ ∣ p ^ (a₁ * a₂) * M_pushforward a₁ k N →
      d₀ ∣ M_pushforward a₁ k N ∧ d₀ ≤ S_bound t a₁ k p) ∧
    (p * d₀ ∣ M_pushforward a₁ k N → d₀ ≤ S_bound t a₁ k p / p) := by
  intro k
  have hM_lo : (a₁ + k - 1).choose k ≤ M_pushforward a₁ k N := by
    unfold M_pushforward
    have h0mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
    have hle := Finset.single_le_sum (f := fun i => (a₁ + k - 1 - i).choose (k - i) * N i)
      (fun _ _ => Nat.zero_le _) h0mem
    simpa [hN0] using hle
  have hM_pos : 1 ≤ M_pushforward a₁ k N := by
    have hch : 1 ≤ (a₁ + k - 1).choose k := by
      have : k ≤ a₁ + k - 1 := by omega
      exact Nat.choose_pos this
    omega
  have hM_hi : M_pushforward a₁ k N ≤ S_bound t a₁ k p := by
    unfold M_pushforward S_bound
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0; simp [hN0]
    · have hle := hNi i (by omega) (by omega)
      calc (a₁ + k - 1 - i).choose (k - i) * N i
          ≤ (a₁ + k - 1 - i).choose (k - i) * (t.choose i * (p - 1) ^ i) :=
            Nat.mul_le_mul_left _ hle
        _ = (a₁ + k - 1 - i).choose (k - i) * t.choose i * (p - 1) ^ i := by ring
  refine ⟨⟨hM_lo, hM_hi⟩, ?_, ?_, ?_⟩
  · intro heq
    have hk1 : k = 1 := by omega
    have hM1 : M_pushforward a₁ 1 N = a₁ + N 1 := by
      unfold M_pushforward
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add]
      simp [hN0, Nat.choose_one_right]
    refine ⟨hM1, ?_⟩
    have hN1 : N 1 ≤ t * (p - 1) := by
      have := hNi 1 le_rfl (by omega)
      simpa using this
    have hmul : t * (p - 1) + t = t * p := by
      cases p with
      | zero => omega
      | succ m => simp [Nat.mul_succ]
    omega
  · intro hp_prime hp_ndvd hdvd
    have h1 : d₀ ∣ p ^ (a₁ * a₂) * M_pushforward a₁ k N :=
      dvd_trans (dvd_mul_left d₀ p) hdvd
    have hcop : Nat.Coprime d₀ (p ^ (a₁ * a₂)) :=
      (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd).symm.pow_right (a₁ * a₂)
    have hdvd_M : d₀ ∣ M_pushforward a₁ k N := hcop.dvd_of_dvd_mul_left h1
    have hd₀_le_M : d₀ ≤ M_pushforward a₁ k N := Nat.le_of_dvd (by omega) hdvd_M
    exact ⟨hdvd_M, le_trans hd₀_le_M hM_hi⟩
  · intro hdvd
    have hle_M : p * d₀ ≤ M_pushforward a₁ k N := Nat.le_of_dvd (by omega) hdvd
    have hle_S : p * d₀ ≤ S_bound t a₁ k p := le_trans hle_M hM_hi
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using hle_S)

/-! ## Part 3: Theorem 6.2 (`hier:elim`) — Hierarchical Three-Case Elimination and Linear `m = 1` Bound -/

lemma S_bound_mono_t {t₁ t₂ a₁ k p : ℕ} (ht : t₁ ≤ t₂) :
    S_bound t₁ a₁ k p ≤ S_bound t₂ a₁ k p := by
  unfold S_bound
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.choose_le_choose i ht))

/-- **Theorem 6.2(b) (`hier:elim`) — Complete Three-Case Hierarchical Elimination Core:**
For `B ≥ 3`, `1 ≤ m ≤ B - 2`, `p ≥ 1`, `B - m ≤ c ≤ B - 1`, `t ≤ B`, `1 ≤ a_1 ≤ t - c`
(the strict Eagon–Northcott jump from Theorem 5.2(a)), `a_1 + c - 1 ≤ β_max ≤ min (a_1 + a_2) t`,
`a_2 ≤ β_max`, `s_2 ≤ a_1^2 / 4 + a_2^2 / 4` (Schur–Jacobson), `r ≥ R_hier B m`,
and `d_0 > D_hier B m p`, derives `a_1 ≤ m`, `s_2 ≤ m^2 / 4 + B^2 / 4`, and all three cases:
- **Case 1 (`a_1 + a_2 > β_max`):** `u * v ≤ a_1 * (B - a_1 + 1)`, `r - c - 2 s_2 ≥ 2 u v + 1`,
  and `¬ (d_0 ≤ porteousDetNat a_1 u v)`.
- **Case 2 (`a_1 + a_2 = β_max ∧ a_2 = c - 1`):** `k = t - (a_1 + a_2) + 1 ≤ m + 2 - a_1`,
  `r - c - 2 s_2 ≥ 2 k + 1`, and `¬ (d_0 ≤ S_bound t a_1 k p / p)`.
- **Case 3 (`a_1 + a_2 = β_max ∧ c ≤ a_2`):** `k = t - (a_1 + a_2) + 1 ≤ m + 1 - a_1`,
  `a_1 * a_2 + k ≤ a_1 * (B - a_1 + 1)`, `r - c - 2 s_2 ≥ 2 (a_1 * a_2 + k) + 1`,
  and `¬ (d_0 ≤ S_bound t a_1 k p)`. -/
theorem hier_elim_general_cases (B m p d₀ c r t a₁ a₂ β_max s₂ : ℕ)
    (hB3 : 3 ≤ B) (hm1 : 1 ≤ m) (_hmB : m ≤ B - 2) (_hp1 : 1 ≤ p)
    (hc_lo : B - m ≤ c) (_hc_hi : c ≤ B - 1)
    (htB : t ≤ B) (ha₁1 : 1 ≤ a₁) (ha₁_tc : a₁ ≤ t - c)
    (hβ_lo : a₁ + c - 1 ≤ β_max) (ha₂β : a₂ ≤ β_max) (hβ_a : β_max ≤ a₁ + a₂) (hβ_t : β_max ≤ t)
    (hs₂_sj : s₂ ≤ a₁ ^ 2 / 4 + a₂ ^ 2 / 4)
    (hr : R_hier B m ≤ r) (hd₀ : D_hier B m p < d₀) :
    -- Case 1: a₁ + a₂ > β_max
    (β_max < a₁ + a₂ →
      let k₀ := a₁ + a₂ - β_max
      let u := a₂ - k₀ + 1
      let v := a₁ - k₀ + 1
      u * v ≤ a₁ * (B - a₁ + 1) ∧
      2 * (u * v) + 1 ≤ r - c - 2 * s₂ ∧
      ¬ (d₀ ≤ porteousDetNat a₁ u v)) ∧
    -- Case 2: a₁ + a₂ = β_max ∧ a₂ = c - 1
    (a₁ + a₂ = β_max → a₂ = c - 1 →
      let k := t - (a₁ + a₂) + 1
      1 ≤ k ∧ k ≤ m + 2 - a₁ ∧
      2 * k + 1 ≤ r - c - 2 * s₂ ∧
      ¬ (d₀ ≤ S_bound t a₁ k p / p)) ∧
    -- Case 3: a₁ + a₂ = β_max ∧ c ≤ a₂
    (a₁ + a₂ = β_max → c ≤ a₂ →
      let k := t - (a₁ + a₂) + 1
      1 ≤ k ∧ k ≤ m + 1 - a₁ ∧
      a₁ * a₂ + k ≤ a₁ * (B - a₁ + 1) ∧
      2 * (a₁ * a₂ + k) + 1 ≤ r - c - 2 * s₂ ∧
      ¬ (d₀ ≤ S_bound t a₁ k p)) := by
  have ha₁m : a₁ ≤ m := by omega
  have ha₂B : a₂ ≤ B := by omega
  have hs₂ : s₂ ≤ m ^ 2 / 4 + B ^ 2 / 4 := by
    have h1 : a₁ ^ 2 / 4 ≤ m ^ 2 / 4 := Nat.div_le_div_right (Nat.pow_le_pow_left ha₁m 2)
    have h2 : a₂ ^ 2 / 4 ≤ B ^ 2 / 4 := Nat.div_le_div_right (Nat.pow_le_pow_left ha₂B 2)
    omega
  have hm0 : m ≠ 0 := by omega
  -- Extract third component of R_hier B m:
  have hr_third : B + 2 * (m ^ 2 / 4) + 2 * (B ^ 2 / 4) +
      2 * (a₁ * (B - a₁ + 1)) ≤ r := by
    have h1 : a₁ * (B - a₁ + 1) ≤ (Finset.Icc 1 m).sup (fun a => a * (B - a + 1)) :=
      Finset.le_sup (f := fun a => a * (B - a + 1)) (Finset.mem_Icc.mpr ⟨ha₁1, ha₁m⟩)
    have h2 : B + 2 * (m ^ 2 / 4) + 2 * (B ^ 2 / 4) +
        2 * ((Finset.Icc 1 m).sup fun a => a * (B - a + 1)) ≤ R_hier B m := by
      unfold R_hier
      rw [if_neg hm0]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    omega
  refine ⟨?_, ?_, ?_⟩
  · -- Case 1: β_max < a₁ + a₂
    intro hlt k₀ u v
    have hk₀1 : 1 ≤ k₀ := by omega
    have hk₀a₁ : k₀ ≤ a₁ := by omega
    have hu1 : 1 ≤ u := by omega
    have hu_le : u ≤ B - a₁ + 1 := by omega
    have hv_le : v ≤ a₁ := by omega
    have huv : u * v ≤ a₁ * (B - a₁ + 1) := by
      calc u * v ≤ (B - a₁ + 1) * a₁ := Nat.mul_le_mul hu_le hv_le
        _ = a₁ * (B - a₁ + 1) := mul_comm _ _
    have hD_C : porteousDetNat a₁ u v ≤ D_hier B m p := by
      unfold D_hier
      rw [if_neg hm0]
      have h1 : porteousDetNat a₁ u (a₁ - k₀ + 1) ≤
          (Finset.Icc 1 (B - a₁ + 1)).sup (fun u' => porteousDetNat a₁ u' (a₁ - k₀ + 1)) :=
        Finset.le_sup (f := fun u' => porteousDetNat a₁ u' (a₁ - k₀ + 1))
          (Finset.mem_Icc.mpr ⟨hu1, hu_le⟩)
      have h2 : (Finset.Icc 1 (B - a₁ + 1)).sup (fun u' => porteousDetNat a₁ u' (a₁ - k₀ + 1)) ≤
          (Finset.Icc 1 a₁).sup (fun k' =>
            (Finset.Icc 1 (B - a₁ + 1)).sup (fun u' => porteousDetNat a₁ u' (a₁ - k' + 1))) :=
        Finset.le_sup (f := fun k' =>
            (Finset.Icc 1 (B - a₁ + 1)).sup (fun u' => porteousDetNat a₁ u' (a₁ - k' + 1)))
          (Finset.mem_Icc.mpr ⟨hk₀1, hk₀a₁⟩)
      have h3 : (Finset.Icc 1 a₁).sup (fun k' =>
            (Finset.Icc 1 (B - a₁ + 1)).sup (fun u' => porteousDetNat a₁ u' (a₁ - k' + 1))) ≤
          (Finset.Icc 1 m).sup (fun a' => (Finset.Icc 1 a').sup (fun k' =>
            (Finset.Icc 1 (B - a' + 1)).sup (fun u' => porteousDetNat a' u' (a' - k' + 1)))) :=
        Finset.le_sup (f := fun a' => (Finset.Icc 1 a').sup (fun k' =>
            (Finset.Icc 1 (B - a' + 1)).sup (fun u' => porteousDetNat a' u' (a' - k' + 1))))
          (Finset.mem_Icc.mpr ⟨ha₁1, ha₁m⟩)
      exact le_trans h1 (le_trans h2 (le_trans h3 (le_trans (le_max_left _ _) (le_max_right _ _))))
    have h2uv : 2 * (u * v) ≤ 2 * (a₁ * (B - a₁ + 1)) := Nat.mul_le_mul_left 2 huv
    have h2s : 2 * s₂ ≤ 2 * (m ^ 2 / 4) + 2 * (B ^ 2 / 4) := by omega
    exact ⟨huv, by omega, by omega⟩
  · -- Case 2: a₁ + a₂ = β_max ∧ a₂ = c - 1
    intro hsum ha₂c k
    have hk1 : 1 ≤ k := by omega
    have hk_le : k ≤ m + 2 - a₁ := by omega
    have hk_le_prod : k ≤ a₁ * (B - a₁ + 1) := by
      have hkB : k ≤ B := by omega
      have hB_le : B ≤ a₁ * (B - a₁ + 1) := by
        have hcast : ((B : ℤ) ≤ (a₁ : ℤ) * ((B : ℤ) - a₁ + 1)) := by
          have : (a₁ : ℤ) * ((B : ℤ) - a₁ + 1) - B = ((a₁ : ℤ) - 1) * ((B : ℤ) - a₁) := by ring
          nlinarith
        have hsub : ((B - a₁ + 1 : ℕ) : ℤ) = (B : ℤ) - a₁ + 1 := by omega
        exact_mod_cast (hsub ▸ hcast)
      omega
    have hD_Sdiv : S_bound t a₁ k p / p ≤ D_hier B m p := by
      have hmono : S_bound t a₁ k p / p ≤ S_bound B a₁ k p / p :=
        Nat.div_le_div_right (S_bound_mono_t htB)
      unfold D_hier
      rw [if_neg hm0]
      have h1 : S_bound B a₁ k p / p ≤
          (Finset.Icc 1 (m + 2 - a₁)).sup (fun k' => S_bound B a₁ k' p / p) :=
        Finset.le_sup (f := fun k' => S_bound B a₁ k' p / p) (Finset.mem_Icc.mpr ⟨hk1, hk_le⟩)
      have h2 : (Finset.Icc 1 (m + 2 - a₁)).sup (fun k' => S_bound B a₁ k' p / p) ≤
          (Finset.Icc 1 m).sup (fun a' =>
            (Finset.Icc 1 (m + 2 - a')).sup (fun k' => S_bound B a' k' p / p)) :=
        Finset.le_sup (f := fun a' =>
            (Finset.Icc 1 (m + 2 - a')).sup (fun k' => S_bound B a' k' p / p))
          (Finset.mem_Icc.mpr ⟨ha₁1, ha₁m⟩)
      exact le_trans hmono (le_trans h1 (le_trans h2
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
    exact ⟨hk1, hk_le, by omega, by omega⟩
  · -- Case 3: a₁ + a₂ = β_max ∧ c ≤ a₂
    intro hsum ha₂c k
    have hk1 : 1 ≤ k := by omega
    have hk_le : k ≤ m + 1 - a₁ := by omega
    have ha₁a₂_k : a₁ * a₂ + k ≤ a₁ * (B - a₁ + 1) := by
      have ha₁2_le : a₁ + a₂ ≤ B := by omega
      have h1 : (a₁ : ℤ) * a₂ + (t - a₁ - a₂ + 1) ≤ (a₁ : ℤ) * ((B : ℤ) - a₁ + 1) := by
        have hstep : (a₁ : ℤ) * ((B : ℤ) - a₁ + 1) - ((a₁ : ℤ) * a₂ + ((B : ℤ) - a₁ - a₂ + 1)) =
            ((a₁ : ℤ) - 1) * ((B : ℤ) - a₁ - a₂) + ((a₁ : ℤ) - 1) := by ring
        nlinarith
      have hsub1 : ((t - (a₁ + a₂) + 1 : ℕ) : ℤ) = (t : ℤ) - a₁ - a₂ + 1 := by omega
      have hsub2 : ((B - a₁ + 1 : ℕ) : ℤ) = (B : ℤ) - a₁ + 1 := by omega
      have h2 : ((a₁ * a₂ + (t - (a₁ + a₂) + 1) : ℕ) : ℤ) ≤ ((a₁ * (B - a₁ + 1) : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hsub1, hsub2]
        exact h1
      exact_mod_cast h2
    have hD_S : S_bound t a₁ k p ≤ D_hier B m p := by
      have hmono : S_bound t a₁ k p ≤ S_bound B a₁ k p := S_bound_mono_t htB
      unfold D_hier
      rw [if_neg hm0]
      have h1 : S_bound B a₁ k p ≤
          (Finset.Icc 1 (m + 1 - a₁)).sup (fun k' => S_bound B a₁ k' p) :=
        Finset.le_sup (f := fun k' => S_bound B a₁ k' p) (Finset.mem_Icc.mpr ⟨hk1, hk_le⟩)
      have h2 : (Finset.Icc 1 (m + 1 - a₁)).sup (fun k' => S_bound B a₁ k' p) ≤
          (Finset.Icc 1 m).sup (fun a' =>
            (Finset.Icc 1 (m + 1 - a')).sup (fun k' => S_bound B a' k' p)) :=
        Finset.le_sup (f := fun a' =>
            (Finset.Icc 1 (m + 1 - a')).sup (fun k' => S_bound B a' k' p))
          (Finset.mem_Icc.mpr ⟨ha₁1, ha₁m⟩)
      exact le_trans hmono (le_trans h1 (le_trans h2
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
    exact ⟨hk1, hk_le, ha₁a₂_k, by omega, by omega⟩

/-- **Theorem 6.2(a) (`hier:elim`) — Exact Linear-in-`p` Bound at `m = 1`, `B ≥ 3`:**
For every `B ≥ 3` and `p ≥ 3`:
1. `S(B, 1, 1, p) < binom(B, 2) * p`;
2. `S(B, 1, 2, p) < binom(B, 2) * p^2` (hence `S(B, 1, 2, p) / p ≤ binom(B, 2) * p - 1`);
3. `D_hier(B, 1, p) ≤ binom(B, 2) * p` (so `n ≥ B * (B - 1) * p + 1` gives `(n + 1)/2 > D_hier(B, 1, p)`);
4. `R_hier(B, 1) = 3 * B + 2 + 2 * (B^2 / 4)`.
In particular for `B = 3`, `D_hier(3, 1, p) ≤ 3 * p` and `R_hier(3, 1) = 15`. -/
theorem hier_elim_linear_m1 (B p : ℕ) (hB3 : 3 ≤ B) (hp3 : 3 ≤ p) :
    S_bound B 1 1 p < B.choose 2 * p ∧
    S_bound B 1 2 p < B.choose 2 * p ^ 2 ∧
    D_hier B 1 p ≤ B.choose 2 * p ∧
    R_hier B 1 = 3 * B + 2 + 2 * (B ^ 2 / 4) := by
  have hch2_eq : 2 * B.choose 2 = B * (B - 1) := by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ B * (B - 1) := by
      rcases Nat.even_or_odd B with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · refine ⟨(2 * k + 1) * k, ?_⟩
        have hsub : 2 * k + 1 - 1 = 2 * k := by omega
        rw [hsub]; ring
    rw [mul_comm, Nat.div_mul_cancel heven]
  have hS1 : S_bound B 1 1 p = 1 + B * (p - 1) := by
    unfold S_bound
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    simp
  have hS2 : S_bound B 1 2 p = 1 + B * (p - 1) + B.choose 2 * (p - 1) ^ 2 := by
    unfold S_bound
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty]
    simp
  have hS1_lt : S_bound B 1 1 p < B.choose 2 * p := by
    rw [hS1]
    have h1 : B ≤ B.choose 2 := by
      have : 2 * B ≤ B * (B - 1) := by
        have h2 : 2 ≤ B - 1 := by omega
        calc 2 * B = B * 2 := mul_comm 2 B
          _ ≤ B * (B - 1) := Nat.mul_le_mul_left B h2
      omega
    have hmul : B * (p - 1) + B = B * p := by
      cases p with
      | zero => omega
      | succ k => simp [Nat.mul_succ]
    have hBp_le : B * p ≤ B.choose 2 * p := Nat.mul_le_mul_right p h1
    omega
  have hS2_lt : S_bound B 1 2 p < B.choose 2 * p ^ 2 := by
    rw [hS2]
    -- Work in ℤ to prove cleanly: 2 * (1 + B*(p-1) + ch2*(p-1)^2) < 2 * ch2 * p^2
    have hch2_z : (2 : ℤ) * (B.choose 2 : ℤ) = (B : ℤ) * ((B : ℤ) - 1) := by
      have : ((B - 1 : ℕ) : ℤ) = (B : ℤ) - 1 := by omega
      have hnat : (2 * B.choose 2 : ℤ) = (B : ℤ) * ((B - 1 : ℕ) : ℤ) := by exact_mod_cast hch2_eq
      rwa [this] at hnat
    have hp_sub : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have hdiff : (2 : ℤ) * (B.choose 2 : ℤ) * (p : ℤ) ^ 2 -
        2 * (1 + (B : ℤ) * ((p : ℤ) - 1) + (B.choose 2 : ℤ) * ((p : ℤ) - 1) ^ 2) =
        2 * (B : ℤ) * ((B : ℤ) - 2) * (p : ℤ) - ((B : ℤ) - 1) * ((B : ℤ) - 2) := by
      linarith [hch2_z, show (2 : ℤ) * (B.choose 2 : ℤ) * ((p : ℤ) ^ 2 - ((p : ℤ) - 1) ^ 2) =
        (B : ℤ) * ((B : ℤ) - 1) * (2 * (p : ℤ) - 1) by rw [hch2_z]; ring]
    have hpos_z : (0 : ℤ) < 2 * (B : ℤ) * ((B : ℤ) - 2) * (p : ℤ) - ((B : ℤ) - 1) * ((B : ℤ) - 2) := by
      have hB_z : (3 : ℤ) ≤ (B : ℤ) := by omega
      have hp_z : (3 : ℤ) ≤ (p : ℤ) := by omega
      nlinarith
    have hlt_z : (1 + (B : ℤ) * ((p - 1 : ℕ) : ℤ) + (B.choose 2 : ℤ) * ((p - 1 : ℕ) : ℤ) ^ 2) <
        (B.choose 2 : ℤ) * (p : ℤ) ^ 2 := by
      rw [hp_sub]; linarith
    exact_mod_cast hlt_z
  have hD1 : D_hier B 1 p ≤ B.choose 2 * p := by
    unfold D_hier
    rw [if_neg (by decide)]
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    have hmaxC : ((Finset.Icc 1 1).sup fun a₁ => (Finset.Icc 1 a₁).sup fun k₀ =>
        (Finset.Icc 1 (B - a₁ + 1)).sup fun u => porteousDetNat a₁ u (a₁ - k₀ + 1)) ≤ 1 := by
      rw [hIcc1, Finset.sup_singleton, hIcc1, Finset.sup_singleton]
      refine Finset.sup_le fun u _ => ?_
      have h1 : porteousDet 1 u 1 = 1 := (porteous_det_complete 1 u 1 le_rfl le_rfl).2.2 rfl
      simp [porteousDetNat, h1]
    have hmaxS : ((Finset.Icc 1 1).sup fun a₁ => (Finset.Icc 1 (1 + 1 - a₁)).sup fun k =>
        S_bound B a₁ k p) = S_bound B 1 1 p := by
      rw [hIcc1, Finset.sup_singleton]
      have h11 : 1 + 1 - 1 = 1 := rfl
      rw [h11, hIcc1, Finset.sup_singleton]
    have hmaxSdiv : ((Finset.Icc 1 1).sup fun a₁ => (Finset.Icc 1 (1 + 2 - a₁)).sup fun k =>
        S_bound B a₁ k p / p) ≤ B.choose 2 * p := by
      rw [hIcc1, Finset.sup_singleton]
      refine Finset.sup_le fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with rfl | rfl
      · exact le_trans (Nat.div_le_self _ _) (le_of_lt hS1_lt)
      · exact le_of_lt ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [sq, mul_assoc] using hS2_lt))
    have hch3 : 3 ≤ B.choose 2 := by
      have : 6 ≤ B * (B - 1) := by
        calc 6 = 3 * 2 := by decide
          _ ≤ B * (B - 1) := Nat.mul_le_mul hB3 (by omega)
      omega
    have hBm1 : B - 1 ≤ B.choose 2 * p := by
      have hB_le_ch : B ≤ B.choose 2 := by
        have : 2 * B ≤ B * (B - 1) := by
          calc 2 * B = B * 2 := mul_comm 2 B
            _ ≤ B * (B - 1) := Nat.mul_le_mul_left B (by omega)
        omega
      have hch_le : B.choose 2 ≤ B.choose 2 * p := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have h1_le : 1 ≤ B.choose 2 * p := by
      have hch_le : B.choose 2 ≤ B.choose 2 * p := Nat.le_mul_of_pos_right _ (by omega)
      omega
    simp only [max_le_iff]
    refine ⟨hBm1, le_trans hmaxC h1_le, ?_, hmaxSdiv⟩
    rw [hmaxS]
    exact le_of_lt hS1_lt
  have hR1 : R_hier B 1 = 3 * B + 2 + 2 * (B ^ 2 / 4) := by
    unfold R_hier
    rw [if_neg (by decide)]
    have hIccB : Finset.Icc (B - 1) (B - 1) = {B - 1} := Finset.Icc_self (B - 1)
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    rw [hIccB, Finset.sup_singleton, hIcc1, Finset.sup_singleton]
    have hsub1 : B - (B - 1) + 1 = 2 := by omega
    have hsub2 : 1 * (B - 1 + 1) = B := by omega
    rw [hsub1, hsub2]
    norm_num
    omega
  exact ⟨hS1_lt, hS2_lt, hD1, hR1⟩

/-! ## Part 4: Remark 6.3 (`hier:compare`) — Exact Numerical Table at `B = 6, p = 11` -/

private lemma porteousDetNat_eval_bound {a₁ u v : ℕ} (hv1 : 1 ≤ v) (hva : v ≤ a₁) (N : ℕ)
    (h : ∏ i : Fin u, ((a₁ + i.val).factorial * (i.val).factorial) ≤
         N * ∏ i : Fin u, ((v + i.val).factorial * (a₁ - v + i.val).factorial)) :
    porteousDetNat a₁ u v ≤ N := by
  have hcl := (porteous_det_complete a₁ u v hv1 hva).1
  rw [← porteousDetNat_cast a₁ u v hv1 hva] at hcl
  have hnat : porteousDetNat a₁ u v *
      (∏ i : Fin u, ((v + i.val).factorial * (a₁ - v + i.val).factorial)) =
      ∏ i : Fin u, ((a₁ + i.val).factorial * (i.val).factorial) := by
    exact_mod_cast hcl
  have hden_pos : 0 < ∏ i : Fin u, ((v + i.val).factorial * (a₁ - v + i.val).factorial) :=
    Finset.prod_pos fun i _ => mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  rw [← hnat] at h
  exact Nat.le_of_mul_le_mul_right h hden_pos

/-- **Remark 6.3 (`hier:compare`) — Exact Numerical Evaluation at `B = 6, p = 11`:**
`D_hier(6, 0, 11) = 5`, `D_hier(6, 1, 11) = 141`, `D_hier(6, 2, 11) = 1960`,
and `D_hier(6, 3, 11) = 21561`. -/
theorem hier_compare_B6_p11 :
    D_hier 6 0 11 = 5 ∧
    D_hier 6 1 11 = 141 ∧
    D_hier 6 2 11 = 1960 ∧
    D_hier 6 3 11 = 21561 := by
  have hC_bound : ∀ a₁ ∈ Finset.Icc 1 3, ∀ k₀ ∈ Finset.Icc 1 a₁, ∀ u ∈ Finset.Icc 1 (6 - a₁ + 1),
      porteousDetNat a₁ u (a₁ - k₀ + 1) ≤ 100 := by
    intro a₁ ha₁ k₀ hk₀ u hu
    rw [Finset.mem_Icc] at ha₁ hk₀ hu
    have ha₁_cases : a₁ = 1 ∨ a₁ = 2 ∨ a₁ = 3 := by omega
    rcases ha₁_cases with rfl | rfl | rfl
    · have hk_eq : k₀ = 1 := by omega
      subst hk_eq
      have h1 := (porteous_det_complete 1 u 1 le_rfl le_rfl).2.2 rfl
      simp [porteousDetNat, h1]
    · have hk_cases : k₀ = 1 ∨ k₀ = 2 := by omega
      rcases hk_cases with rfl | rfl
      · have h1 := (porteous_det_complete 2 u 2 (by decide) le_rfl).2.2 rfl
        simp [porteousDetNat, h1]
      · have hu_cases : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by omega
        rcases hu_cases with rfl | rfl | rfl | rfl | rfl <;>
          exact porteousDetNat_eval_bound (by decide) (by decide) 100 (by decide)
    · have hk_cases : k₀ = 1 ∨ k₀ = 2 ∨ k₀ = 3 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · have h1 := (porteous_det_complete 3 u 3 (by decide) le_rfl).2.2 rfl
        simp [porteousDetNat, h1]
      · have hu_cases : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
        rcases hu_cases with rfl | rfl | rfl | rfl <;>
          exact porteousDetNat_eval_bound (by decide) (by decide) 100 (by decide)
      · have hu_cases : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
        rcases hu_cases with rfl | rfl | rfl | rfl <;>
          exact porteousDetNat_eval_bound (by decide) (by decide) 100 (by decide)
  have hmaxC_le : ∀ m : ℕ, m ≤ 3 →
      ((Finset.Icc 1 m).sup fun a₁ => (Finset.Icc 1 a₁).sup fun k₀ =>
        (Finset.Icc 1 (6 - a₁ + 1)).sup fun u => porteousDetNat a₁ u (a₁ - k₀ + 1)) ≤ 100 := by
    intro m hm
    refine Finset.sup_le fun a₁ ha₁ => Finset.sup_le fun k₀ hk₀ => Finset.sup_le fun u hu => ?_
    exact hC_bound a₁ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha₁).1,
      le_trans (Finset.mem_Icc.mp ha₁).2 hm⟩) k₀ hk₀ u hu
  refine ⟨by simp [D_hier], ?_, ?_, ?_⟩
  · unfold D_hier
    rw [if_neg (by decide)]
    dsimp only
    have hS : ((Finset.Icc 1 1).sup fun a₁ => (Finset.Icc 1 (1 + 1 - a₁)).sup fun k =>
        S_bound 6 a₁ k 11) = 61 := by decide
    have hSd : ((Finset.Icc 1 1).sup fun a₁ => (Finset.Icc 1 (1 + 2 - a₁)).sup fun k =>
        S_bound 6 a₁ k 11 / 11) = 141 := by decide
    have hC := hmaxC_le 1 (by decide)
    rw [hS, hSd]; omega
  · unfold D_hier
    rw [if_neg (by decide)]
    dsimp only
    have hS : ((Finset.Icc 1 2).sup fun a₁ => (Finset.Icc 1 (2 + 1 - a₁)).sup fun k =>
        S_bound 6 a₁ k 11) = 1561 := by decide
    have hSd : ((Finset.Icc 1 2).sup fun a₁ => (Finset.Icc 1 (2 + 2 - a₁)).sup fun k =>
        S_bound 6 a₁ k 11 / 11) = 1960 := by decide
    have hC := hmaxC_le 2 (by decide)
    rw [hS, hSd]; omega
  · unfold D_hier
    rw [if_neg (by decide)]
    dsimp only
    have hS : ((Finset.Icc 1 3).sup fun a₁ => (Finset.Icc 1 (3 + 1 - a₁)).sup fun k =>
        S_bound 6 a₁ k 11) = 21561 := by decide
    have hSd : ((Finset.Icc 1 3).sup fun a₁ => (Finset.Icc 1 (3 + 2 - a₁)).sup fun k =>
        S_bound 6 a₁ k 11 / 11) = 15596 := by decide
    have hC := hmaxC_le 3 le_rfl
    rw [hS, hSd]; omega

/-- Non-vacuous witness for Theorem 6.1 (`j0_chern_bounds`) at `p = 3, t = 2, a₁ = 1, a₂ = 1, k = 1`:
`N 0 = 1, N 1 = 2` gives `M_{1, 1} = 3`, `1 ≤ 3 ≤ S(2, 1, 1, 3) = 5`, and `3 ≤ 2 * 3 - 1 = 5`. -/
theorem j0_chern_witness :
    let N : ℕ → ℕ := fun i => if i = 0 then 1 else 2
    1 ≤ M_pushforward 1 1 N ∧ M_pushforward 1 1 N ≤ S_bound 2 1 1 3 ∧
      M_pushforward 1 1 N = 3 := by
  have h := (j0_chern_bounds 3 5 2 1 1 (fun i => if i = 0 then 1 else 2)
    (by decide) (by decide) (by decide) (by decide) rfl
    (fun i hi1 hi2 => by
      have hi : i = 1 := by omega
      rw [hi]
      decide))
  refine ⟨by simpa using h.1.1, by simpa using h.1.2, by simpa using (h.2.1 rfl).1⟩

end ChernPoly
