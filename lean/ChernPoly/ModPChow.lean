-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ChernPoly.Defs
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public section
noncomputable section

namespace ChernPoly

/-! # Lemma 2.1 (`modp:chow`): Unconditional Mod-`p` Derivation Nilpotency & Local Length

Complete commutative-algebraic formalization of the proof of Lemma 2.1 (`modp:chow`):
1. Iterated Leibniz congruence for any derivation `D : Derivation ℤ R₀ R₀`:
   `D^[k] (s * Q^M) - s * M.descFactorial k * Q^(M - k) * (D Q)^k ∈ Ideal.span {Q^(M - k + 1)}`.
2. Unconditional `p`-th power non-containment: for any prime `p` with `CharP R₀ p`,
   ideal `𝔓 ≤ 𝔔` (`𝔔` prime), derivations `D_1, …, D_m` preserving `𝔓`, and `Q ∈ R₀` whose
   derivatives `H_j = D_j(Q)` generate an ideal not contained in `𝔔` (in particular whenever
   `Ideal.height 𝔔 < Ideal.height (Ideal.span (Set.range (fun j => D j Q)))`), we have
   `Q^M ∉ 𝔓 R_{0, 𝔔}` for every `1 ≤ M ≤ p - 1`.
3. Strictly descending local chain `A > (Q) > … > (Q^{p-1}) > 0` in
   `A = Localization.AtPrime 𝔔 ⧸ 𝔓 R_{0, 𝔔}` whenever `Q ∈ 𝔔`, forcing `Module.length A A ≥ p`,
   and whenever `Module.length A A = ℓ` divides `p^d`, forcing `p ∣ ℓ` (and `p ∣ ℓ * deg`).
4. Concrete compiled non-vacuous witness (`p = 3`, `R₀ = 𝔽_3[x]`, `𝔓 = (x^3)`, `𝔔 = (x)`).
-/

/-! ## Part 1: Iterated Leibniz congruence -/

/-- Iterated Leibniz congruence in any commutative ring `R₀`:
for any derivation `D : Derivation k₀ R₀ R₀`, `s Q : R₀`, and `k ≤ M`,
`D^[k] (s * Q^M) - s * (M.descFactorial k : R₀) * Q^(M - k) * (D Q)^k ∈ Ideal.span {Q^(M - k + 1)}`. -/
theorem derivation_iter_mul_pow_sub_mem {k₀ R₀ : Type*} [CommRing k₀] [CommRing R₀] [Algebra k₀ R₀]
    (D : Derivation k₀ R₀ R₀) (s Q : R₀) (M : ℕ) :
    ∀ k ≤ M,
      D^[k] (s * Q ^ M) - s * (M.descFactorial k : R₀) * Q ^ (M - k) * (D Q) ^ k ∈
        Ideal.span ({Q ^ (M - k + 1)} : Set R₀) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hkM
    have hk_le : k ≤ M := Nat.le_of_succ_le hkM
    rcases Ideal.mem_span_singleton.mp (ih hk_le) with ⟨r, hr⟩
    have hprev :
        D^[k] (s * Q ^ M) =
          s * (M.descFactorial k : R₀) * Q ^ (M - k) * (D Q) ^ k + Q ^ (M - k + 1) * r := by
      linear_combination hr
    rw [Function.iterate_succ_apply', hprev, map_add]
    have hMsub : M - k = (M - (k + 1)) + 1 := by omega
    have hMsub2 : M - k + 1 = (M - (k + 1) + 1) + 1 := by omega
    -- Differentiate first term: D(A * Q^(M-k)) where A = s * desc(M,k) * (D Q)^k
    let A : R₀ := s * (M.descFactorial k : R₀) * (D Q) ^ k
    have hterm1 :
        D (s * (M.descFactorial k : R₀) * Q ^ (M - k) * (D Q) ^ k) =
          D A * Q ^ (M - k) + A * ((M - k : ℕ) : R₀) * Q ^ (M - (k + 1)) * D Q := by
      have hre : s * (M.descFactorial k : R₀) * Q ^ (M - k) * (D Q) ^ k = A * Q ^ (M - k) := by
        dsimp [A]; ring
      rw [hre, Derivation.leibniz, Derivation.leibniz_pow]
      have hpred : M - k - 1 = M - (k + 1) := by omega
      rw [hpred]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
    -- Differentiate second term: D(Q^(M-k+1) * r)
    have hterm2 :
        D (Q ^ (M - k + 1) * r) =
          Q ^ (M - k + 1) * D r + r * ((M - k + 1 : ℕ) : R₀) * Q ^ (M - k) * D Q := by
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul]
      ring
    rw [hterm1, hterm2]
    have hdesc : (M.descFactorial (k + 1) : R₀) = (M.descFactorial k : R₀) * ((M - k : ℕ) : R₀) := by
      rw [Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
    rw [Ideal.mem_span_singleton]
    refine ⟨D A + Q * D r + r * ((M - k + 1 : ℕ) : R₀) * D Q, ?_⟩
    have hpow1 : Q ^ (M - k) = Q ^ (M - (k + 1) + 1) := by rw [hMsub]
    have hpow2 : Q ^ (M - k + 1) = Q ^ (M - (k + 1) + 1) * Q := by
      rw [hMsub2, pow_succ]
    rw [hpow1, hpow2, hdesc]
    dsimp [A]
    rw [pow_succ]
    ring

/-- Specialization of `derivation_iter_mul_pow_sub_mem` at `k = M`:
`D^[M] (s * Q^M) - s * M! * (D Q)^M ∈ Ideal.span {Q}`. -/
theorem derivation_iter_mul_pow_top {k₀ R₀ : Type*} [CommRing k₀] [CommRing R₀] [Algebra k₀ R₀]
    (D : Derivation k₀ R₀ R₀) (s Q : R₀) (M : ℕ) :
    D^[M] (s * Q ^ M) - s * (M.factorial : R₀) * (D Q) ^ M ∈ Ideal.span ({Q} : Set R₀) := by
  have h := derivation_iter_mul_pow_sub_mem D s Q M M le_rfl
  simpa [Nat.descFactorial_self] using h

/-- If a derivation preserves an ideal `𝔓`, then so does every iterate `D^[k]`. -/
theorem derivation_iter_mem {k₀ R₀ : Type*} [CommRing k₀] [CommRing R₀] [Algebra k₀ R₀]
    (D : Derivation k₀ R₀ R₀) (𝔓 : Ideal R₀) (hD : ∀ x ∈ 𝔓, D x ∈ 𝔓) :
    ∀ k : ℕ, ∀ x ∈ 𝔓, D^[k] x ∈ 𝔓 := by
  intro k
  induction k with
  | zero => intro x hx; exact hx
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    exact hD _ (ih x hx)

/-! ## Part 2: Unconditional `p`-th power non-containment in `R_{0, 𝔔}` (Lemma 2.1) -/

/-- **Lemma 2.1 (`modp:chow`), derivation non-containment step:**
In any commutative ring `R₀` of prime characteristic `p`, let `𝔓 ≤ 𝔔` with `𝔔` prime, and let
`D_1, …, D_m : Derivation k₀ R₀ R₀` preserve `𝔓`. If `Ideal.span {D_j(Q)}` is not contained in `𝔔`,
then `Q^M ∉ 𝔓 R_{0, 𝔔}` for every `1 ≤ M ≤ p - 1`. -/
theorem modp_derivation_pow_not_mem {k₀ R₀ : Type*} [CommRing k₀] [CommRing R₀] [Algebra k₀ R₀]
    (p m : ℕ) [Fact p.Prime] [CharP R₀ p]
    (𝔓 𝔔 : Ideal R₀) [𝔔.IsPrime] (hPQ : 𝔓 ≤ 𝔔)
    (Q : R₀) (D : Fin m → Derivation k₀ R₀ R₀)
    (hD_pres : ∀ j : Fin m, ∀ x ∈ 𝔓, D j x ∈ 𝔓)
    (hH_not_le : ¬ Ideal.span (Set.range fun j : Fin m => D j Q) ≤ 𝔔)
    (M : ℕ) (hM1 : 1 ≤ M) (hMp : M ≤ p - 1) :
    algebraMap R₀ (Localization.AtPrime 𝔔) (Q ^ M) ∉
      𝔓.map (algebraMap R₀ (Localization.AtPrime 𝔔)) := by
  intro hmem
  -- Characterize membership in 𝔓 R_{0, 𝔔}: ∃ s ∉ 𝔔, s * Q^M ∈ 𝔓
  rw [IsLocalization.mem_map_algebraMap_iff 𝔔.primeCompl (Localization.AtPrime 𝔔)] at hmem
  rcases hmem with ⟨⟨⟨a, haP⟩, s⟩, hloc⟩
  have hloc' : algebraMap R₀ (Localization.AtPrime 𝔔) a =
      algebraMap R₀ (Localization.AtPrime 𝔔) (Q ^ M * (s : R₀)) := by
    simpa [map_mul] using hloc.symm
  rcases (IsLocalization.eq_iff_exists 𝔔.primeCompl (Localization.AtPrime 𝔔)).mp hloc' with ⟨c, hc⟩
  have hcs : (c : R₀) * (s : R₀) ∉ 𝔔 := 𝔔.primeCompl.mul_mem c.2 s.2
  have hcsQ : (c : R₀) * (s : R₀) * Q ^ M ∈ 𝔓 := by
    have heq : (c : R₀) * (s : R₀) * Q ^ M = (c : R₀) * a := by
      linear_combination -hc
    rw [heq]
    exact 𝔓.mul_mem_left (c : R₀) haP
  -- Step 1: Q ∈ 𝔔 (since c * s * Q^M ∈ 𝔓 ≤ 𝔔, c * s ∉ 𝔔, and 𝔔 is prime)
  have hQ_mem : Q ∈ 𝔔 := by
    have hQM : Q ^ M ∈ 𝔔 := (‹𝔔.IsPrime›.mem_or_mem (hPQ hcsQ)).resolve_left hcs
    exact ‹𝔔.IsPrime›.mem_of_pow_mem M hQM
  -- Step 2: M! is a unit in R₀ (since M < p and p is prime, gcd(M!, p) = 1)
  have hfac_unit : IsUnit (M.factorial : R₀) := by
    have hp : p.Prime := Fact.out
    have hndvd : ¬ p ∣ M.factorial := by
      have haux : ∀ k : ℕ, k < p → ¬ p ∣ k.factorial := by
        intro k
        induction k with
        | zero =>
          intro _ h1
          exact hp.not_dvd_one h1
        | succ k ih =>
          intro hk hdiv
          rw [Nat.factorial_succ] at hdiv
          rcases hp.dvd_mul.mp hdiv with h1 | h2
          · exact absurd (Nat.le_of_dvd (Nat.succ_pos k) h1) (by omega)
          · exact ih (by omega) h2
      exact haux M (by omega)
    have hcop : Nat.Coprime p M.factorial := hp.coprime_iff_not_dvd.mpr hndvd
    have hgcd := Nat.gcd_eq_gcd_ab p M.factorial
    rw [hcop.gcd_eq_one] at hgcd
    have hcast : ((1 : ℕ) : R₀) =
        ((p : ℤ) : R₀) * (Nat.gcdA p M.factorial : R₀) +
        ((M.factorial : ℤ) : R₀) * (Nat.gcdB p M.factorial : R₀) := by
      have := congrArg (Int.cast : ℤ → R₀) hgcd
      simpa using this
    have hp0 : ((p : ℤ) : R₀) = 0 := by
      rw [Int.cast_natCast, CharP.cast_eq_zero]
    rw [hp0, zero_mul, zero_add, Int.cast_natCast, Nat.cast_one] at hcast
    exact isUnit_iff_exists_inv.mpr ⟨(Nat.gcdB p M.factorial : R₀), hcast.symm⟩
  -- Step 3: For every j, D j Q ∈ 𝔔, contradicting hH_not_le
  apply hH_not_le
  rw [Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  have hiter : (D j)^[M] ((c : R₀) * (s : R₀) * Q ^ M) ∈ 𝔔 :=
    hPQ (derivation_iter_mem (D j) 𝔓 (hD_pres j) M _ hcsQ)
  have hleib := derivation_iter_mul_pow_top (D j) ((c : R₀) * (s : R₀)) Q M
  have hleibQ : (D j)^[M] ((c : R₀) * (s : R₀) * Q ^ M) -
      (c : R₀) * (s : R₀) * (M.factorial : R₀) * (D j Q) ^ M ∈ 𝔔 :=
    (Ideal.span_singleton_le_iff_mem 𝔔).mpr hQ_mem hleib
  have hprod_mem : (c : R₀) * (s : R₀) * (M.factorial : R₀) * (D j Q) ^ M ∈ 𝔔 := by
    have := 𝔔.sub_mem hiter hleibQ
    simpa using this
  have hfac_not_mem : (M.factorial : R₀) ∉ 𝔔 := by
    intro hm
    exact ‹𝔔.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem 𝔔 hm hfac_unit)
  have hcsf : (c : R₀) * (s : R₀) * (M.factorial : R₀) ∉ 𝔔 :=
    𝔔.primeCompl.mul_mem hcs hfac_not_mem
  have hDjM : (D j Q) ^ M ∈ 𝔔 := (‹𝔔.IsPrime›.mem_or_mem hprod_mem).resolve_left hcsf
  exact ‹𝔔.IsPrime›.mem_of_pow_mem M hDjM

/-- Height-hypothesis version of `modp_derivation_pow_not_mem` matching Lemma 2.1 directly:
if `𝔔.height < (Ideal.span (Set.range (fun j => D j Q))).height`, then `Q^M ∉ 𝔓 R_{0, 𝔔}`
for all `1 ≤ M ≤ p - 1`. -/
theorem modp_derivation_pow_not_mem_of_height {k₀ R₀ : Type*} [CommRing k₀] [CommRing R₀] [Algebra k₀ R₀]
    (p m : ℕ) [Fact p.Prime] [CharP R₀ p]
    (𝔓 𝔔 : Ideal R₀) [𝔔.IsPrime] (hPQ : 𝔓 ≤ 𝔔)
    (Q : R₀) (D : Fin m → Derivation k₀ R₀ R₀)
    (hD_pres : ∀ j : Fin m, ∀ x ∈ 𝔓, D j x ∈ 𝔓)
    (hht : 𝔔.height < (Ideal.span (Set.range fun j : Fin m => D j Q)).height)
    (M : ℕ) (hM1 : 1 ≤ M) (hMp : M ≤ p - 1) :
    algebraMap R₀ (Localization.AtPrime 𝔔) (Q ^ M) ∉
      𝔓.map (algebraMap R₀ (Localization.AtPrime 𝔔)) := by
  refine modp_derivation_pow_not_mem p m 𝔓 𝔔 hPQ Q D hD_pres ?_ M hM1 hMp
  intro hle
  exact not_le_of_gt hht (Ideal.height_mono hle)

/-! ## Part 3: Local Nakayama length bound `ℓ ≥ p` and `p ∣ ℓ` (Lemma 2.1) -/

/-- **Lemma 2.1 (`modp:chow`), Nakayama length and `p`-divisibility step:**
In any local commutative ring `A` with an element `qA ∈ IsLocalRing.maximalIdeal A` satisfying
`qA ^ (p - 1) ≠ 0` (`p` prime):
1. The chain `A > (qA) > (qA^2) > … > (qA^(p-1)) > 0` is strictly descending, giving
   `p ≤ Module.length A A`.
2. If `Module.length A A = ℓ` (finite) and `ℓ ∣ p ^ d` for some `d`, then `p ∣ ℓ`
   (and consequently `p ∣ ℓ * deg` for any `deg`). -/
theorem modp_local_length_ge_and_dvd {A : Type*} [CommRing A] [IsLocalRing A]
    (p : ℕ) [Fact p.Prime] (qA : A)
    (hq_max : qA ∈ IsLocalRing.maximalIdeal A)
    (hq_pow : qA ^ (p - 1) ≠ 0) :
    (p : ℕ∞) ≤ Module.length A A ∧
      ∀ (ℓ d : ℕ), Module.length A A = (ℓ : ℕ∞) → ℓ ∣ p ^ d → p ∣ ℓ := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  -- Show Ideal.span {qA^(k+1)} < Ideal.span {qA^k} for every k ≤ p - 1 (at k = p - 1, span {0} < span {qA^(p-1)})
  have hstrict : ∀ k : ℕ, k < p - 1 →
      Ideal.span ({qA ^ (k + 1)} : Set A) < Ideal.span ({qA ^ k} : Set A) := by
    intro k hk
    refine lt_of_le_of_ne (Ideal.span_singleton_le_span_singleton.mpr ⟨qA, by rw [pow_succ]⟩) ?_
    intro heq
    have hmem : qA ^ k ∈ Ideal.span ({qA ^ (k + 1)} : Set A) := by
      rw [heq]; exact Ideal.subset_span rfl
    rcases Ideal.mem_span_singleton.mp hmem with ⟨r, hr⟩
    have h1 : (1 - qA * r) * qA ^ k = 0 := by
      calc (1 - qA * r) * qA ^ k
          = qA ^ k - qA ^ (k + 1) * r := by rw [pow_succ]; ring
        _ = 0 := sub_eq_zero.mpr hr
    have hunit : IsUnit (1 - qA * r) := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmax
      have hqr : qA * r ∈ IsLocalRing.maximalIdeal A :=
        (IsLocalRing.maximalIdeal A).mul_mem_right r hq_max
      have h1mem : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
        simpa using (IsLocalRing.maximalIdeal A).add_mem hmax hqr
      exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
        (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
    have hqk0 : qA ^ k = 0 := by
      rcases hunit with ⟨u, hu⟩
      have := congrArg (fun x => (↑u⁻¹ : A) * x) h1
      rw [← hu, ← mul_assoc, Units.inv_mul, one_mul, mul_zero] at this
      exact this
    apply hq_pow
    have hsplit : p - 1 = k + (p - 1 - k) := by omega
    rw [hsplit, pow_add, hqk0, zero_mul]
  -- Build a strictly ascending chain of submodules of length p:
  --   0 < (qA^(p-1)) < (qA^(p-2)) < ... < (qA) < (1) = ⊤
  let chain : LTSeries (Submodule A A) :=
    { length := p
      toFun := fun i =>
        if i.val = 0 then ⊥
        else Ideal.span ({qA ^ (p - i.val)} : Set A)
      step := fun i => by
        change (if i.castSucc.val = 0 then ⊥ else Ideal.span ({qA ^ (p - i.castSucc.val)} : Set A)) <
          (if i.succ.val = 0 then ⊥ else Ideal.span ({qA ^ (p - i.succ.val)} : Set A))
        simp only [Fin.val_castSucc, Fin.val_succ]
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte, zero_add, Nat.one_ne_zero]
          rw [bot_lt_iff_ne_bot]
          intro hbot
          have hmem : qA ^ (p - 1) ∈ (⊥ : Ideal A) := hbot ▸ Ideal.subset_span rfl
          exact hq_pow (Ideal.mem_bot.mp hmem)
        · have hi_lt : i.val < p := i.isLt
          have hsucc_ne : i.val + 1 ≠ 0 := Nat.succ_ne_zero _
          simp only [hi0, hsucc_ne, ↓reduceIte]
          have hsub : p - i.val = (p - (i.val + 1)) + 1 := by omega
          rw [hsub]
          exact hstrict (p - (i.val + 1)) (by omega) }
  have hlen : (p : ℕ∞) ≤ Module.length A A := by
    rw [← WithBot.coe_le_coe, Module.coe_length]
    exact Order.LTSeries.length_le_krullDim chain
  refine ⟨hlen, fun ℓ d hℓ hdvd => ?_⟩
  have hple : p ≤ ℓ := by
    rw [hℓ] at hlen
    exact_mod_cast hlen
  rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨k, _, hk⟩
  subst hk
  rcases k with _ | k
  · simp at hple; omega
  · exact dvd_pow_self p (Nat.succ_ne_zero k)

/-- Combined Lemma 2.1 (`modp:chow`) local-length theorem connecting `modp_derivation_pow_not_mem`
directly to `A = Localization.AtPrime 𝔔 ⧸ 𝔓 R_{0, 𝔔}`. -/
theorem modp_chow_local_length_dvd {k₀ R₀ : Type*} [CommRing k₀] [CommRing R₀] [Algebra k₀ R₀]
    (p m : ℕ) [Fact p.Prime] [CharP R₀ p]
    (𝔓 𝔔 : Ideal R₀) [𝔔.IsPrime] (hPQ : 𝔓 ≤ 𝔔)
    (Q : R₀) (hQ : Q ∈ 𝔔)
    (D : Fin m → Derivation k₀ R₀ R₀)
    (hD_pres : ∀ j : Fin m, ∀ x ∈ 𝔓, D j x ∈ 𝔓)
    (hH_not_le : ¬ Ideal.span (Set.range fun j : Fin m => D j Q) ≤ 𝔔) :
    let A := Localization.AtPrime 𝔔 ⧸ 𝔓.map (algebraMap R₀ (Localization.AtPrime 𝔔))
    (p : ℕ∞) ≤ Module.length A A ∧
      ∀ (ℓ d : ℕ), Module.length A A = (ℓ : ℕ∞) → ℓ ∣ p ^ d → p ∣ ℓ := by
  intro A
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  -- First show 𝔓.map (algebraMap R₀ R_{0,𝔔}) ≠ ⊤ so A is a local ring
  have hmap_le : 𝔓.map (algebraMap R₀ (Localization.AtPrime 𝔔)) ≤
      IsLocalRing.maximalIdeal (Localization.AtPrime 𝔔) := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔔 x]
    exact hPQ hx
  have hmap_ne_top : 𝔓.map (algebraMap R₀ (Localization.AtPrime 𝔔)) ≠ ⊤ := by
    intro htop
    rw [htop] at hmap_le
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_unique hmap_le)
  have : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hmap_ne_top
  have : IsLocalRing A :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let qA : A := Ideal.Quotient.mk _ (algebraMap R₀ (Localization.AtPrime 𝔔) Q)
  have hq_max : qA ∈ IsLocalRing.maximalIdeal A := by
    rw [IsLocalRing.mem_maximalIdeal]
    intro hunit
    rcases hunit with ⟨u, hu⟩
    have hinv := Ideal.Quotient.mk_surjective (↑u⁻¹ : A)
    rcases hinv with ⟨y, hy⟩
    have hmul : Ideal.Quotient.mk (𝔓.map (algebraMap R₀ (Localization.AtPrime 𝔔)))
        (algebraMap R₀ (Localization.AtPrime 𝔔) Q * y) = 1 := by
      rw [map_mul, hy]
      change qA * (↑u⁻¹ : A) = 1
      rw [← hu]
      exact Units.mul_inv u
    have hsub : algebraMap R₀ (Localization.AtPrime 𝔔) Q * y - 1 ∈
        𝔓.map (algebraMap R₀ (Localization.AtPrime 𝔔)) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hmul, sub_self]
    have hsub_max := hmap_le hsub
    have hQ_max : algebraMap R₀ (Localization.AtPrime 𝔔) Q ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime 𝔔) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔔 Q).mpr hQ
    have h1_max : (1 : Localization.AtPrime 𝔔) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime 𝔔) := by
      have := (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔔)).sub_mem
        ((IsLocalRing.maximalIdeal _).mul_mem_right y hQ_max) hsub_max
      rwa [sub_sub_cancel] at this
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1_max isUnit_one)
  have hq_pow : qA ^ (p - 1) ≠ 0 := by
    intro h0
    have hpow_eq : qA ^ (p - 1) =
        Ideal.Quotient.mk _ (algebraMap R₀ (Localization.AtPrime 𝔔) (Q ^ (p - 1))) := by
      simp [qA, map_pow]
    rw [hpow_eq, Ideal.Quotient.eq_zero_iff_mem] at h0
    exact modp_derivation_pow_not_mem p m 𝔓 𝔔 hPQ Q D hD_pres hH_not_le
      (p - 1) (by omega) le_rfl h0
  exact modp_local_length_ge_and_dvd p qA hq_max hq_pow

/-! ## Part 4: Concrete compiled non-vacuous witness for Lemma 2.1 -/

/-- Prime ideal `(X)` in `(ZMod 3)[X]` used in `modp_chow_witness`. -/
def witnessPrimeIdeal : Ideal (Polynomial (ZMod 3)) :=
  Ideal.span {Polynomial.X}

instance instIsPrimeWitnessPrimeIdeal : witnessPrimeIdeal.IsPrime := by
  unfold witnessPrimeIdeal
  rw [Ideal.span_singleton_prime Polynomial.X_ne_zero]
  exact Polynomial.prime_X

/-- Non-vacuous witness for Lemma 2.1: in `R₀ = (ZMod 3)[X]` (`p = 3`), with `Q = X`,
`𝔓 = (X^3)`, `𝔔 = (X)`, and `D = d/dX` (which preserves `(X^3)` because `d/dX(X^3 f) = 3 X^2 f + X^3 f' = X^3 f'`
in characteristic `3`!), we have `D Q = 1 ∉ (X)`, and `modp_derivation_pow_not_mem` gives
`X^2 ∉ (X^3) R_{0, (X)}`. -/
theorem modp_chow_witness :
    let R₀ := Polynomial (ZMod 3)
    let Q : R₀ := Polynomial.X
    let 𝔓 : Ideal R₀ := Ideal.span {Q ^ 3}
    algebraMap R₀ (Localization.AtPrime witnessPrimeIdeal) (Q ^ 2) ∉
      𝔓.map (algebraMap R₀ (Localization.AtPrime witnessPrimeIdeal)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro R₀ Q 𝔓
  let 𝔔 : Ideal R₀ := witnessPrimeIdeal
  let derivD : Derivation ℤ R₀ R₀ :=
    { toLinearMap := (Polynomial.derivative (R := ZMod 3)).restrictScalars ℤ
      map_one_eq_zero' := Polynomial.derivative_one
      leibniz' := fun a b => by
        change Polynomial.derivative (a * b) = a * Polynomial.derivative b + b * Polynomial.derivative a
        rw [Polynomial.derivative_mul]
        ring }
  let D : Fin 1 → Derivation ℤ R₀ R₀ := fun _ => derivD
  refine modp_derivation_pow_not_mem 3 1 𝔓 𝔔 ?_ Q D ?_ ?_ 2 (by omega) (by omega)
  · change Ideal.span {Q ^ 3} ≤ Ideal.span {Q}
    rw [Ideal.span_singleton_le_span_singleton]
    exact ⟨Q ^ 2, by ring⟩
  · intro _ x hx
    rcases Ideal.mem_span_singleton.mp hx with ⟨f, rfl⟩
    rw [Ideal.mem_span_singleton]
    refine ⟨Polynomial.derivative f, ?_⟩
    change Polynomial.derivative (Polynomial.X ^ 3 * f) = Polynomial.X ^ 3 * Polynomial.derivative f
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]
    have h3 : (3 : ZMod 3) = 0 := by simpa using CharP.cast_eq_zero (ZMod 3) 3
    simp [h3]
  · intro hle
    have h1 : (1 : R₀) ∈ Ideal.span ({Q} : Set R₀) := by
      apply hle
      refine Ideal.subset_span ⟨0, ?_⟩
      change Polynomial.derivative (Polynomial.X : Polynomial (ZMod 3)) = 1
      exact Polynomial.derivative_X
    rcases Ideal.mem_span_singleton.mp h1 with ⟨g, hg⟩
    have := congrArg (fun P : Polynomial (ZMod 3) => P.coeff 0) hg
    dsimp only [Q] at this
    rw [Polynomial.mul_coeff_zero] at this
    simp at this

end ChernPoly
