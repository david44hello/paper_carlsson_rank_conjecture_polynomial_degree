-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ChernPoly.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace ChernPoly

/-! # Section 7: Unconditional Two-Block Width-`(4L + 4)n` Propagation Without `p ∤ d_0` (Theorem 7.1)

Formalizes the complete unconditional divisibility elimination and two-ended width propagation
core of **Theorem 7.1 (`twoblock:prop`)**, requiring NO `p ∤ d_0` hypothesis:
1. **Even inductive step (`k = 2ℓ - 1 → 2ℓ`):** Rules out `a = 2`, `a = 1 (J = ∅)`,
   `a = 1 (J = Ω')`, and `a = 1 (∅ ≠ J ⊊ Ω')` from `d_0 ∤ ℓ(ℓ p + 1)` and
   `d_0 ∤ (ℓ + 1)(ℓ p + 1)`.
2. **Odd inductive step (`k = 2ℓ → 2ℓ + 1`):** Rules out `a = 2`, `a = 1 (J = ∅)`,
   `a = 1 (J = Ω')`, and `a = 1 (∅ ≠ J ⊊ Ω')` from `d_0 ∤ (ℓ + 1)(ℓ p + 1)` and
   `d_0 ∤ (ℓ + 1)^2 p`.
3. **Two-ended meeting bound:** For `d_0 > 2L + 2`, vanishing of `H^{d + jn}` and `H^{D - jn}`
   for `1 ≤ j ≤ 2L + 1` forces `D - d ≥ (4L + 4) n` (width at least `4L + 5` occupied degrees).
4. **Width-`8n` specialization (`L = 1`):** For odd `n ≥ 9` with `d_0 ∤ 2(p + 1)` and `d_0 ∤ 4p`,
   proves `d_0 > 4` and `TwoBlockDivAvoids 1 p d_0`.
5. Concrete compiled non-vacuous witnesses (including `p ∣ d_0` cases!).
-/

/-! ## Part 1: Even inductive step (`k = 2ℓ - 1 → 2ℓ`) without `p ∤ d_0` -/

/-- **Theorem 7.1 (`twoblock:prop`) — Even Step Divisibility Elimination (`k = 2ℓ - 1 → 2ℓ`):**
Let `p` be a prime, `ℓ ≥ 1`, `d_0 ≥ 1`, with `d_0 ∤ ℓ(ℓ p + 1)` and `d_0 ∤ (ℓ + 1)(ℓ p + 1)`
(NO `p ∤ d_0` hypothesis!). Then all four obstruction branches for `a ∈ {1, 2}` are impossible:
1. `a = 2`: `¬ (p d_0 ∣ (ℓ p + 1)^2)`;
2. `a = 1, J_{2ℓ} = ∅`: `¬ (p d_0 ∣ (ℓ p + 1))`;
3. `a = 1, J_{2ℓ} = Ω'`: for every `b' ≤ 2(p - 1)`, `¬ (p d_0 ∣ (ℓ p + b'))`;
4. `a = 1, ∅ ≠ J_{2ℓ} ⊊ Ω'`: for any finite family of irreducible components `(m_i, deg_i)`
   (`ι : Type*`, `[Fintype ι]`, `[Nonempty ι]`) with `1 ≤ deg_i ≤ p - 1`, `b' ≤ 2(p - 1)`,
   `∀ i, p d_0 ∣ (ℓ p + b') * deg_i`, and `((∑ i, m_i * deg_i : ℕ) : ZMod (p * d_0)) = ℓ p + 1`,
   contradiction (`False`). -/
theorem twoblock_even_step_elim (p ℓ d₀ : ℕ) [Fact p.Prime]
    (hℓ1 : 1 ≤ ℓ) (hd₀1 : 1 ≤ d₀)
    (hnd1 : ¬ (d₀ ∣ ℓ * (ℓ * p + 1)))
    (hnd2 : ¬ (d₀ ∣ (ℓ + 1) * (ℓ * p + 1))) :
    ¬ (p * d₀ ∣ (ℓ * p + 1) ^ 2) ∧
    ¬ (p * d₀ ∣ (ℓ * p + 1)) ∧
    (∀ b' : ℕ, b' ≤ 2 * (p - 1) → ¬ (p * d₀ ∣ ℓ * p + b')) ∧
    (∀ {ι : Type} [Fintype ι] [Nonempty ι] (m deg : ι → ℕ) (b' : ℕ),
      b' ≤ 2 * (p - 1) →
      (∀ i : ι, 1 ≤ deg i ∧ deg i ≤ p - 1) →
      (∀ i : ι, p * d₀ ∣ (ℓ * p + b') * deg i) →
      ((∑ i : ι, m i * deg i : ℕ) : ZMod (p * d₀)) = ((ℓ * p + 1 : ℕ) : ZMod (p * d₀)) →
      False) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hcop_p : Nat.Coprime p (ℓ * p + 1) := by
    rw [Nat.coprime_comm]
    simpa [mul_comm] using (Nat.coprime_mul_left_add_right ℓ p 1).mpr (Nat.coprime_one_left p)
  have hnot_p_dvd : ¬ (p ∣ ℓ * p + 1) := fun h =>
    hp.not_dvd_one (by
      have := (Nat.dvd_add_right (dvd_mul_left p ℓ)).mp h
      exact this)
  -- Helper: if p ∣ ℓ*p + b' with b' ≤ 2*(p-1), then ℓ*p + b' = ℓ*p or (ℓ+1)*p
  have h_eps : ∀ b' : ℕ, b' ≤ 2 * (p - 1) → p ∣ ℓ * p + b' →
      ℓ * p + b' = ℓ * p ∨ ℓ * p + b' = (ℓ + 1) * p := by
    intro b' hb' hpb
    have hpb' : p ∣ b' := (Nat.dvd_add_right (dvd_mul_left p ℓ)).mp hpb
    rcases hpb' with ⟨q, rfl⟩
    have hq_le : q ≤ 1 := by
      have h1 : 2 * (p - 1) < 2 * p := by omega
      have h2 : p * q < 2 * p := lt_of_le_of_lt hb' h1
      nlinarith
    have hq01 : q = 0 ∨ q = 1 := by omega
    rcases hq01 with rfl | rfl
    · left; ring
    · right; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- a = 2
    intro hdvd
    have hp_sq : p ∣ (ℓ * p + 1) ^ 2 := dvd_trans (dvd_mul_right p d₀) hdvd
    exact hnot_p_dvd (hp.dvd_of_dvd_pow hp_sq)
  · -- a = 1, J = ∅
    intro hdvd
    exact hnot_p_dvd (dvd_trans (dvd_mul_right p d₀) hdvd)
  · -- a = 1, J = Ω'
    intro b' hb' hdvd
    have hpb : p ∣ ℓ * p + b' := dvd_trans (dvd_mul_right p d₀) hdvd
    rcases h_eps b' hb' hpb with h0 | h1
    · rw [h0] at hdvd
      have hd₀_ℓ : d₀ ∣ ℓ := (mul_dvd_mul_iff_left hp.ne_zero).mp (by simpa [mul_comm] using hdvd)
      exact hnd1 (dvd_mul_of_dvd_left hd₀_ℓ _)
    · rw [h1] at hdvd
      have hd₀_ℓ1 : d₀ ∣ ℓ + 1 := (mul_dvd_mul_iff_left hp.ne_zero).mp (by simpa [mul_comm] using hdvd)
      exact hnd2 (dvd_mul_of_dvd_left hd₀_ℓ1 _)
  · -- a = 1, ∅ ≠ J ⊊ Ω'
    intro ι _ hne m deg b' hb' hdeg hdvd hsum
    obtain ⟨i₀⟩ := hne
    have hdeg_i₀ := hdeg i₀
    have hp_ndvd_deg : ¬ (p ∣ deg i₀) := fun h => by
      have := Nat.le_of_dvd (by omega) h
      omega
    have hp_prod : p ∣ (ℓ * p + b') * deg i₀ := dvd_trans (dvd_mul_right p d₀) (hdvd i₀)
    have hpb : p ∣ ℓ * p + b' := (hp.dvd_mul.mp hp_prod).resolve_right hp_ndvd_deg
    -- Extract ε ∈ {ℓ, ℓ + 1} with ℓ*p + b' = ε*p
    have h_exists_eps : ∃ ε : ℕ, (ε = ℓ ∨ ε = ℓ + 1) ∧ ℓ * p + b' = ε * p := by
      rcases h_eps b' hb' hpb with h0 | h1
      · exact ⟨ℓ, Or.inl rfl, h0⟩
      · exact ⟨ℓ + 1, Or.inr rfl, h1⟩
    rcases h_exists_eps with ⟨ε, hε_eq, hε_mul⟩
    have hd₀_deg : ∀ i : ι, d₀ ∣ ε * deg i := by
      intro i
      have hi := hdvd i
      rw [hε_mul] at hi
      have hmul : p * d₀ ∣ p * (ε * deg i) := by simpa [mul_assoc, mul_left_comm, mul_comm] using hi
      exact (mul_dvd_mul_iff_left hp.ne_zero).mp hmul
    have hd₀_sum : d₀ ∣ ε * (∑ i : ι, m i * deg i) := by
      rw [Finset.mul_sum]
      refine Finset.dvd_sum fun i _ => ?_
      have : ε * (m i * deg i) = m i * (ε * deg i) := by ring
      rw [this]
      exact dvd_mul_of_dvd_right (hd₀_deg i) (m i)
    -- From hsum in ZMod (p * d₀), deduce equality in ZMod d₀:
    let red : ZMod (p * d₀) →+* ZMod d₀ := ZMod.castHom (dvd_mul_left d₀ p) (ZMod d₀)
    have hsum_d₀ : ((∑ i : ι, m i * deg i : ℕ) : ZMod d₀) = ((ℓ * p + 1 : ℕ) : ZMod d₀) := by
      have := congrArg red hsum
      simpa [map_natCast] using this
    have hzero : ((ε * (ℓ * p + 1) : ℕ) : ZMod d₀) = 0 := by
      rw [Nat.cast_mul, ← hsum_d₀, ← Nat.cast_mul]
      exact (ZMod.natCast_eq_zero_iff _ d₀).mpr hd₀_sum
    have hd₀_fin : d₀ ∣ ε * (ℓ * p + 1) := (ZMod.natCast_eq_zero_iff _ d₀).mp hzero
    rcases hε_eq with rfl | rfl
    · exact hnd1 hd₀_fin
    · exact hnd2 hd₀_fin

/-! ## Part 2: Odd inductive step (`k = 2ℓ → 2ℓ + 1`) without `p ∤ d_0` -/

/-- **Theorem 7.1 (`twoblock:prop`) — Odd Step Divisibility Elimination (`k = 2ℓ → 2ℓ + 1`):**
Let `p` be an odd prime (`3 ≤ p`), `ℓ ≥ 1`, `d_0 ≥ 1`, with `d_0 ∤ (ℓ + 1)(ℓ p + 1)` and
`d_0 ∤ (ℓ + 1)^2 p` (NO `p ∤ d_0` hypothesis!). Then all four obstruction branches for `a ∈ {1, 2}`
are impossible:
1. `a = 2`: `¬ (p d_0 ∣ ((ℓ + 1) p)^2)`;
2. `a = 1, J_{2ℓ+1} = ∅`: `¬ (p d_0 ∣ (ℓ + 1) p)`;
3. `a = 1, J_{2ℓ+1} = Ω'`: for every `b' ≤ 2(p - 1)`, `¬ (p d_0 ∣ ℓ p + 1 + b')`;
4. `a = 1, ∅ ≠ J_{2ℓ+1} ⊊ Ω'`: for any finite nonempty family `(m_i, deg_i)` with
   `1 ≤ deg_i ≤ p - 1`, `b' ≤ 2(p - 1)`, `∀ i, p d_0 ∣ (ℓ p + 1 + b') * deg_i`, and
   `((∑ i, m_i * deg_i : ℕ) : ZMod (p * d_0)) = (ℓ + 1) p`, contradiction (`False`). -/
theorem twoblock_odd_step_elim (p ℓ d₀ : ℕ) [Fact p.Prime]
    (hp3 : 3 ≤ p) (hℓ1 : 1 ≤ ℓ) (hd₀1 : 1 ≤ d₀)
    (hnd2 : ¬ (d₀ ∣ (ℓ + 1) * (ℓ * p + 1)))
    (hnd3 : ¬ (d₀ ∣ (ℓ + 1) ^ 2 * p)) :
    ¬ (p * d₀ ∣ ((ℓ + 1) * p) ^ 2) ∧
    ¬ (p * d₀ ∣ (ℓ + 1) * p) ∧
    (∀ b' : ℕ, b' ≤ 2 * (p - 1) → ¬ (p * d₀ ∣ ℓ * p + 1 + b')) ∧
    (∀ {ι : Type} [Fintype ι] [Nonempty ι] (m deg : ι → ℕ) (b' : ℕ),
      b' ≤ 2 * (p - 1) →
      (∀ i : ι, 1 ≤ deg i ∧ deg i ≤ p - 1) →
      (∀ i : ι, p * d₀ ∣ (ℓ * p + 1 + b') * deg i) →
      ((∑ i : ι, m i * deg i : ℕ) : ZMod (p * d₀)) = (((ℓ + 1) * p : ℕ) : ZMod (p * d₀)) →
      False) := by
  have hp : p.Prime := Fact.out
  -- Helper: if p ∣ ℓ*p + 1 + b' with b' ≤ 2*(p-1), then ℓ*p + 1 + b' = (ℓ + 1) * p
  have h_uniq : ∀ b' : ℕ, b' ≤ 2 * (p - 1) → p ∣ ℓ * p + 1 + b' →
      ℓ * p + 1 + b' = (ℓ + 1) * p := by
    intro b' hb' hpb
    have hlo : ℓ * p < ℓ * p + 1 + b' := by omega
    have hhi : ℓ * p + 1 + b' < (ℓ + 2) * p := by
      have : (ℓ + 2) * p = ℓ * p + 2 * p := by ring
      omega
    rcases hpb with ⟨q, hq⟩
    have hq_eq : q = ℓ + 1 := by
      have h1 : ℓ < q := by nlinarith
      have h2 : q < ℓ + 2 := by nlinarith
      omega
    rw [hq, hq_eq, mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- a = 2
    intro hdvd
    have h1 : p * d₀ ∣ p * ((ℓ + 1) ^ 2 * p) := by
      simpa [mul_pow, pow_two, mul_assoc, mul_left_comm, mul_comm] using hdvd
    exact hnd3 ((mul_dvd_mul_iff_left hp.ne_zero).mp h1)
  · -- a = 1, J = ∅
    intro hdvd
    have hd₀_ℓ1 : d₀ ∣ ℓ + 1 :=
      (mul_dvd_mul_iff_left hp.ne_zero).mp (by simpa [mul_comm] using hdvd)
    exact hnd2 (dvd_mul_of_dvd_left hd₀_ℓ1 _)
  · -- a = 1, J = Ω'
    intro b' hb' hdvd
    have hpb : p ∣ ℓ * p + 1 + b' := dvd_trans (dvd_mul_right p d₀) hdvd
    rw [h_uniq b' hb' hpb] at hdvd
    have hd₀_ℓ1 : d₀ ∣ ℓ + 1 :=
      (mul_dvd_mul_iff_left hp.ne_zero).mp (by simpa [mul_comm] using hdvd)
    exact hnd2 (dvd_mul_of_dvd_left hd₀_ℓ1 _)
  · -- a = 1, ∅ ≠ J ⊊ Ω'
    intro ι _ hne m deg b' hb' hdeg hdvd hsum
    obtain ⟨i₀⟩ := hne
    have hdeg_i₀ := hdeg i₀
    have hp_ndvd_deg : ¬ (p ∣ deg i₀) := fun h => by
      have := Nat.le_of_dvd (by omega) h
      omega
    have hp_prod : p ∣ (ℓ * p + 1 + b') * deg i₀ := dvd_trans (dvd_mul_right p d₀) (hdvd i₀)
    have hpb : p ∣ ℓ * p + 1 + b' := (hp.dvd_mul.mp hp_prod).resolve_right hp_ndvd_deg
    have heq : ℓ * p + 1 + b' = (ℓ + 1) * p := h_uniq b' hb' hpb
    have hd₀_deg : ∀ i : ι, d₀ ∣ (ℓ + 1) * deg i := by
      intro i
      have hi := hdvd i
      rw [heq] at hi
      have hmul : p * d₀ ∣ p * ((ℓ + 1) * deg i) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hi
      exact (mul_dvd_mul_iff_left hp.ne_zero).mp hmul
    have hd₀_sum : d₀ ∣ (ℓ + 1) * (∑ i : ι, m i * deg i) := by
      rw [Finset.mul_sum]
      refine Finset.dvd_sum fun i _ => ?_
      have : (ℓ + 1) * (m i * deg i) = m i * ((ℓ + 1) * deg i) := by ring
      rw [this]
      exact dvd_mul_of_dvd_right (hd₀_deg i) (m i)
    let red : ZMod (p * d₀) →+* ZMod d₀ := ZMod.castHom (dvd_mul_left d₀ p) (ZMod d₀)
    have hsum_d₀ : ((∑ i : ι, m i * deg i : ℕ) : ZMod d₀) = (((ℓ + 1) * p : ℕ) : ZMod d₀) := by
      have := congrArg red hsum
      simpa [map_natCast] using this
    have hzero : (((ℓ + 1) ^ 2 * p : ℕ) : ZMod d₀) = 0 := by
      have hmul_eq : (ℓ + 1) ^ 2 * p = (ℓ + 1) * ((ℓ + 1) * p) := by ring
      rw [hmul_eq, Nat.cast_mul, ← hsum_d₀, ← Nat.cast_mul]
      exact (ZMod.natCast_eq_zero_iff _ d₀).mpr hd₀_sum
    exact hnd3 ((ZMod.natCast_eq_zero_iff _ d₀).mp hzero)

/-! ## Part 3: Two-ended meeting step and `L = 1` width-`8n` specialization -/

/-- **Theorem 7.1 (`twoblock:prop`) — Two-Ended Meeting Step:**
If `H_zero j` holds for both `1 ≤ j ≤ 2L + 1` (from the bottom) and `1 ≤ m - j ≤ 2L + 1`
(from the top), `m ≥ 1`, `d_0 > 2L + 2`, and total interior vanishing implies `d_0 ∣ (m + 1) / 2`,
then `4L + 4 ≤ m` (forcing `D - d ≥ (4L + 4) n`). -/
theorem twoblock_both_ends_width (L m d₀ : ℕ) (H_zero : ℕ → Prop)
    (hm1 : 1 ≤ m) (_hm_odd : m % 2 = 1) (hd₀ : 2 * L + 2 < d₀)
    (hbot : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * L + 1 → H_zero j)
    (htop : ∀ j : ℕ, 1 ≤ j → j ≤ 2 * L + 1 → H_zero (m - j))
    (htwo : (∀ j : ℕ, 1 ≤ j → j < m → H_zero j) → d₀ ∣ (m + 1) / 2) :
    4 * L + 4 ≤ m := by
  by_contra hlt
  have hm_le : m ≤ 4 * L + 3 := by omega
  have hall : ∀ j : ℕ, 1 ≤ j → j < m → H_zero j := by
    intro j hj1 hjm
    by_cases h1 : j ≤ 2 * L + 1
    · exact hbot j hj1 h1
    · have h2 : 1 ≤ m - j ∧ m - j ≤ 2 * L + 1 := by omega
      have hsub : m - (m - j) = j := Nat.sub_sub_self (le_of_lt hjm)
      simpa [hsub] using htop (m - j) h2.1 h2.2
  have hdvd := htwo hall
  have hpos : 0 < (m + 1) / 2 := by omega
  have hle : d₀ ≤ (m + 1) / 2 := Nat.le_of_dvd hpos hdvd
  omega

/-- **Theorem 7.1(b) (`twoblock:prop`) — Width-`8n` Specialization (`L = 1`):**
For any `p` and odd `n ≥ 9`, putting `d_0 = (n + 1)/2`, if `d_0 ∤ 2(p + 1)` and `d_0 ∤ 4p`,
then `d_0 > 4` and `TwoBlockDivAvoids 1 p d_0` (automatically including `d_0 ∤ p + 1`). -/
theorem twoblock_width_8n_L1 (p n : ℕ) (hn9 : 9 ≤ n) (_hn_odd : n % 2 = 1)
    (h1 : ¬ ((n + 1) / 2 ∣ 2 * (p + 1)))
    (h2 : ¬ ((n + 1) / 2 ∣ 4 * p)) :
    2 * 1 + 2 < (n + 1) / 2 ∧ TwoBlockDivAvoids 1 p ((n + 1) / 2) := by
  refine ⟨by omega, fun ℓ hℓ1 hℓle => ?_⟩
  have hℓ : ℓ = 1 := by omega
  subst hℓ
  refine ⟨fun hd => h1 ?_, by simpa using h1, by simpa using h2⟩
  simpa using dvd_mul_of_dvd_right hd 2

/-- Non-vacuous witness for Theorem 7.1 (`twoblock_even_step_elim` & `twoblock_odd_step_elim`)
in the **`p ∣ d_0` regime** (`p = 3`, `n = 17`, `d_0 = 9`, `L = 1`), where `p ∣ d_0` holds
yet `d_0 = 9 > 4`, `9 ∤ 8 = 2(3 + 1)`, and `9 ∤ 12 = 4 · 3`! -/
theorem twoblock_prop_pdiv_witness :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    3 ∣ (17 + 1) / 2 ∧
    TwoBlockDivAvoids 1 3 ((17 + 1) / 2) ∧
    ¬ (3 * 9 ∣ (1 * 3 + 1) ^ 2) ∧
    ¬ (3 * 9 ∣ ((1 + 1) * 3) ^ 2) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hL1 := twoblock_width_8n_L1 3 17 (by decide) (by decide) (by decide) (by decide)
  have hav := hL1.2 1 le_rfl le_rfl
  have hev := twoblock_even_step_elim 3 1 9 le_rfl (by decide) hav.1 hav.2.1
  have hod := twoblock_odd_step_elim 3 1 9 le_rfl le_rfl (by decide) hav.2.1 hav.2.2
  exact ⟨by decide, hL1.2, hev.1, hod.1⟩

end ChernPoly
