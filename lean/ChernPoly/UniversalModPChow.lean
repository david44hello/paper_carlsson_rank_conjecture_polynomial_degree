-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ChernPoly.Defs
public import ChernPoly.ModPChow
public import ChernPoly.PolyDimension
public import ChernPoly.UniversalDeriv
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section
noncomputable section

open MvPolynomial Ideal

namespace ChernPoly

/-! # Lemma 2.1 (`modp:chow`): Unconditional Mod-`p` Derivation Nilpotency & Local Length

Complete unconditional commutative-algebraic formalization of Lemma 2.1 (`modp:chow`)
directly on the universal Frobenius-root polynomial `universalPolyQ` and `universalPolyP`
over `K = Frac(k[T_0, …, T_{N-1}] / p_Z)`, valid for EVERY prime `p` (without requiring
`p ∤ d_0`), establishing:
1. Finiteness and `p`-power degree of the Frobenius extension `K / K^p`:
   `∃ d ≤ N, Module.Finite (frobenius K p).fieldRange K ∧ Module.finrank (frobenius K p).fieldRange K = p ^ d`.
2. Free-module basis of `A = Localization.AtPrime Q₂ ⧸ (P.map φ) R_{0, Q₂}` over `κ(P) = Frac(K[ξ] / P)`
   of dimension `p ^ d`.
3. Artinian local length–dimension identity:
   `Module.length A A ≠ ⊤ ∧ Module.finrank κ A = (Module.length A A).toNat * Module.finrank κ (A ⧸ 𝔪)`.
4. **Main theorem (`modp_chow_universal_length_dvd`)**: for any prime `P ⊂ K[ξ]` containing
   `universalPolyP` with `ht(P) < r - c - s`, letting `Q₂ = (P.map φ).radical`:
   - `Q₂.IsPrime`, `Q₂.comap φ = P`, `Q₂.height = P.height`, `universalPolyQ ∈ Q₂`,
   - `Q^M ∉ (P.map φ) R_{0, Q₂}` for all `1 ≤ M ≤ p - 1`,
   - `(p : ℕ∞) ≤ Module.length A A`, `Module.length A A ≠ ⊤`, and `p ∣ (Module.length A A).toNat`.
5. Concrete compiled non-vacuous nonlinear witness (`p = 3`, `F_i = X_i^2`, `ht(P) = 1 < 5`).
-/

/-! ## Section 1: Purely inseparable degree `[K : K^p] = p ^ d` -/

section FrobeniusDegree

/-- If `E / L` is a field extension of prime characteristic `p` and `x ∈ E` satisfies `x ^ p ∈ L`,
then `L(x) / L` is finite of degree `1` or `p`. -/
lemma finrank_adjoin_simple_pow_prime {L E : Type*} [Field L] [Field E] [Algebra L E]
    (p : ℕ) [Fact p.Prime] [CharP L p] (x : E) (hxp : ∃ a : L, algebraMap L E a = x ^ p) :
    Module.Finite L (IntermediateField.adjoin L ({x} : Set E)) ∧
      (Module.finrank L (IntermediateField.adjoin L ({x} : Set E)) = 1 ∨
       Module.finrank L (IntermediateField.adjoin L ({x} : Set E)) = p) := by
  have hp : p.Prime := Fact.out
  have : CharP E p := charP_of_injective_algebraMap (algebraMap L E).injective p
  rcases hxp with ⟨a, ha⟩
  have hint : IsIntegral L x := by
    refine ⟨Polynomial.X ^ p - Polynomial.C a, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C a hp.ne_zero
    · simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, ha]
  have : Module.Finite L (IntermediateField.adjoin L ({x} : Set E)) :=
    IntermediateField.adjoin.finiteDimensional hint
  refine ⟨inferInstance, ?_⟩
  by_cases hxL : x ∈ (⊥ : IntermediateField L E)
  · left
    have hbot : IntermediateField.adjoin L ({x} : Set E) = ⊥ := by
      rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rwa [hy]
    rw [hbot]
    exact IntermediateField.finrank_bot
  · right
    rw [IntermediateField.adjoin.finrank hint]
    set q := minpoly L x with hq_def
    have hq_monic : q.Monic := minpoly.monic hint
    have hq_dvd : q ∣ Polynomial.X ^ p - Polynomial.C a := by
      refine minpoly.dvd L x ?_
      simp [Polynomial.aeval_X_pow, Polynomial.aeval_C, ha]
    have hmap_dvd : q.map (algebraMap L E) ∣ (Polynomial.X - Polynomial.C x) ^ p := by
      have hsub : (Polynomial.X ^ p - Polynomial.C a).map (algebraMap L E) =
          (Polynomial.X - Polynomial.C x) ^ p := by
        rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, ha,
          sub_pow_char, Polynomial.C_pow]
      rw [← hsub]
      exact Polynomial.map_dvd (algebraMap L E) hq_dvd
    have hlin_irred : Irreducible (Polynomial.X - Polynomial.C x : Polynomial E) :=
      Polynomial.irreducible_X_sub_C x
    have hlin_prime : Prime (Polynomial.X - Polynomial.C x : Polynomial E) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hlin_irred
    rcases (dvd_prime_pow hlin_prime p).mp hmap_dvd with ⟨m, hm_le, u, hu⟩
    have hmon1 : (q.map (algebraMap L E)).Monic := hq_monic.map (algebraMap L E)
    have hmon2 : ((Polynomial.X - Polynomial.C x) ^ m).Monic := (Polynomial.monic_X_sub_C x).pow m
    have hu1 : (u : Polynomial E) = 1 := by
      have hlc := congrArg Polynomial.leadingCoeff hu
      rw [Polynomial.leadingCoeff_mul, hmon1.leadingCoeff, one_mul, hmon2.leadingCoeff] at hlc
      have hdeg_u : (u : Polynomial E).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_u] at hlc ⊢
      rw [Polynomial.leadingCoeff_C] at hlc
      rw [hlc, map_one]
    have hq_map : q.map (algebraMap L E) = (Polynomial.X - Polynomial.C x) ^ m := by
      rw [← hu, hu1, mul_one]
    have hdeg_eq : q.natDegree = m := by
      have h1 : (q.map (algebraMap L E)).natDegree = q.natDegree :=
        Polynomial.natDegree_map_eq_of_injective (algebraMap L E).injective q
      rw [hq_map, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at h1
      exact h1.symm
    have hm_pos : 0 < m := by
      rw [← hdeg_eq]
      exact minpoly.natDegree_pos hint
    by_contra hne
    have hm_lt : m < p := lt_of_le_of_ne hm_le (hdeg_eq ▸ hne)
    -- Inspect the coefficient of X^(m - 1) in q.map (algebraMap L E) = (X - C x)^m:
    -- It equals -(m : E) * x, and also algebraMap L E (q.coeff (m - 1))!
    have hcoeff_eq : algebraMap L E (q.coeff (m - 1)) = -((m : E) * x) := by
      have h1 := congrArg (fun f : Polynomial E => f.coeff (m - 1)) hq_map
      rw [Polynomial.coeff_map] at h1
      rw [h1]
      have hsub : (Polynomial.X - Polynomial.C x : Polynomial E) =
          Polynomial.X + Polynomial.C (-x) := by
        rw [map_neg, sub_eq_add_neg]
      rw [hsub, add_pow, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      rw [Finset.sum_eq_single (m - 1)]
      · have hsub1 : m - (m - 1) = 1 := by omega
        rw [hsub1, pow_one, mul_assoc, ← Polynomial.C_eq_natCast, ← map_mul, mul_comm (Polynomial.X ^ (m - 1)),
          Polynomial.coeff_C_mul_X_pow]
        simp only [↓reduceIte]
        have hch : m.choose (m - 1) = m := by
          rw [← Nat.choose_symm (by omega : m - 1 ≤ m), hsub1, Nat.choose_one_right]
        rw [hch]
        ring
      · intro j hj hne_j
        rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul,
          mul_comm (Polynomial.X ^ j), Polynomial.coeff_C_mul_X_pow]
        simp [Ne.symm hne_j]
      · intro hnot
        exact absurd (Finset.mem_range_succ_iff.mpr (Nat.sub_le m 1)) hnot
    have hm_ne_zero : (m : L) ≠ 0 := by
      intro hm0
      have hdvd : p ∣ m := (CharP.cast_eq_zero_iff L p m).mp hm0
      exact absurd (Nat.le_of_dvd hm_pos hdvd) (by omega)
    have hx_eq : x = algebraMap L E (-(q.coeff (m - 1) / (m : L))) := by
      rw [map_neg, map_div₀, map_natCast, hcoeff_eq]
      have hmE_ne : (m : E) ≠ 0 := by
        intro h0
        apply hm_ne_zero
        exact (algebraMap L E).injective (by rw [map_natCast, map_zero, h0])
      field_simp [hmE_ne]
    apply hxL
    rw [IntermediateField.mem_bot]
    exact ⟨-(q.coeff (m - 1) / (m : L)), hx_eq.symm⟩

/-- The intermediate field generated over `F₀ = (frobenius K p).fieldRange` by all generic
coordinates `genericCoord p_Z i` equals `⊤`. -/
private lemma adjoin_genericCoord_eq_top {k : Type*} [Field k] [PerfectField k]
    (p N : ℕ) [Fact p.Prime] [CharP k p]
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime] :
    let K := FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)
    letI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    let F₀ : Subfield K := (frobenius K p).fieldRange
    IntermediateField.adjoin F₀ { x : K | ∃ i : Fin N, i.val < N ∧ x = genericCoord p_Z i } = ⊤ := by
  intro K F₀
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  set SN : IntermediateField F₀ K :=
    IntermediateField.adjoin F₀ { x : K | ∃ i : Fin N, i.val < N ∧ x = genericCoord p_Z i }
  rw [eq_top_iff]
  intro z _
  let toK : MvPolynomial (Fin N) k →+* K :=
    (algebraMap (MvPolynomial (Fin N) k ⧸ p_Z) K).comp (Ideal.Quotient.mk p_Z)
  have hmem_C : ∀ c : k, toK (MvPolynomial.C c) ∈ SN := by
    intro c
    rcases surjective_frobenius k p c with ⟨b₀, hb₀⟩
    have h1 : b₀ ^ p = c := hb₀
    have h2 : toK (MvPolynomial.C c) = (toK (MvPolynomial.C b₀)) ^ p := by
      rw [← h1, map_pow, RingHom.map_pow]
    rw [h2]
    exact SN.algebraMap_mem (⟨(toK (MvPolynomial.C b₀)) ^ p, ⟨toK (MvPolynomial.C b₀), rfl⟩⟩ : F₀)
  have hmem_poly : ∀ f : MvPolynomial (Fin N) k, toK f ∈ SN := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c => exact hmem_C c
    | add f g hf hg => rw [RingHom.map_add]; exact SN.add_mem hf hg
    | mul_X f i hf =>
      rw [RingHom.map_mul]
      exact SN.mul_mem hf (IntermediateField.subset_adjoin F₀ _ ⟨i, i.isLt, rfl⟩)
  have hmem_quot : ∀ q : MvPolynomial (Fin N) k ⧸ p_Z,
      algebraMap (MvPolynomial (Fin N) k ⧸ p_Z) K q ∈ SN := by
    intro q
    rcases Ideal.Quotient.mk_surjective q with ⟨f, rfl⟩
    exact hmem_poly f
  rcases IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin N) k ⧸ p_Z)) z with
    ⟨⟨a, b⟩, rfl⟩
  dsimp only
  rw [IsFractionRing.mk'_eq_div]
  exact SN.div_mem (hmem_quot a) (hmem_quot b.1)

set_option maxHeartbeats 400000 in
/-- Over a perfect field `k` of prime characteristic `p`, for any prime ideal `p_Z ⊂ k[T_0,…,T_{N-1}]`
with `K = Frac(k[T] / p_Z)` and `F₀ = (frobenius K p).fieldRange`, we have
`Module.Finite F₀ K` and `∃ d ≤ N, Module.finrank F₀ K = p ^ d`. -/
theorem frobenius_fieldRange_finrank_pow {k : Type*} [Field k] [PerfectField k]
    (p N : ℕ) [Fact p.Prime] [CharP k p]
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime] :
    let K := FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)
    letI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    let F₀ : Subfield K := (frobenius K p).fieldRange
    Module.Finite F₀ K ∧ ∃ d ≤ N, Module.finrank F₀ K = p ^ d := by
  intro K
  let : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  let F₀ : Subfield K := (frobenius K p).fieldRange
  have : CharP F₀ p := (RingHom.charP_iff_charP F₀.subtype p).mpr inferInstance
  -- Inductively adjoin the first n generators genericCoord p_Z i to F₀
  have hind : ∀ n (hn : n ≤ N),
      let S : IntermediateField F₀ K :=
        IntermediateField.adjoin F₀ { x : K | ∃ i : Fin N, i.val < n ∧ x = genericCoord p_Z i }
      Module.Finite F₀ S ∧ ∃ d ≤ n, Module.finrank F₀ S = p ^ d := by
    intro n
    induction n with
    | zero =>
      intro _ S
      have hS : S = ⊥ := by
        rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
        rintro x ⟨i, hi, _⟩
        omega
      rw [hS]
      refine ⟨inferInstance, 0, le_rfl, ?_⟩
      simp
    | succ n ih =>
      intro hn S
      let Sprev : IntermediateField F₀ K :=
        IntermediateField.adjoin F₀ { x : K | ∃ i : Fin N, i.val < n ∧ x = genericCoord p_Z i }
      obtain ⟨hfin_prev, d, hd_le, hdim_prev⟩ := ih (Nat.le_of_succ_le hn)
      have : Module.Finite F₀ Sprev := hfin_prev
      have : CharP Sprev p := (RingHom.charP_iff_charP Sprev.val.toRingHom p).mpr inferInstance
      let x : K := genericCoord p_Z ⟨n, hn⟩
      let Snext : IntermediateField Sprev K := IntermediateField.adjoin Sprev ({x} : Set K)
      have hxp : ∃ a : Sprev, algebraMap Sprev K a = x ^ p := by
        have hxF : x ^ p ∈ F₀ := ⟨x, rfl⟩
        exact ⟨⟨x ^ p, Sprev.algebraMap_mem ⟨x ^ p, hxF⟩⟩, rfl⟩
      obtain ⟨hfin_step, hdim_step⟩ := finrank_adjoin_simple_pow_prime p x hxp
      have : Module.Finite Sprev Snext := hfin_step
      have hEq : ∀ y : K, y ∈ S ↔ y ∈ Snext := by
        intro y
        constructor
        · intro hy
          have hle : S ≤ Snext.restrictScalars F₀ := by
            rw [IntermediateField.adjoin_le_iff]
            rintro z ⟨i, hi, rfl⟩
            by_cases hlt : i.val < n
            · have hz : genericCoord p_Z i ∈ Sprev :=
                IntermediateField.subset_adjoin F₀ _ ⟨i, hlt, rfl⟩
              exact Snext.algebraMap_mem ⟨genericCoord p_Z i, hz⟩
            · have hi_lt : i.val < n + 1 := hi
              have hi_eq : i = ⟨n, hn⟩ := Fin.ext (by change i.val = n; omega)
              rw [hi_eq]
              exact IntermediateField.subset_adjoin Sprev {x} rfl
          exact hle hy
        · intro hy
          have hsub_prev : Sprev ≤ S := by
            rw [IntermediateField.adjoin_le_iff]
            rintro z ⟨i, hi, rfl⟩
            exact IntermediateField.subset_adjoin F₀ _ ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
          let T : IntermediateField Sprev K :=
            { carrier := S.carrier
              mul_mem' := S.mul_mem'
              add_mem' := S.add_mem'
              inv_mem' := S.inv_mem'
              algebraMap_mem' := fun a => hsub_prev a.2 }
          have hxT : x ∈ T :=
            IntermediateField.subset_adjoin F₀ _ ⟨⟨n, hn⟩, Nat.lt_succ_self n, rfl⟩
          have hle : Snext ≤ T := by
            rw [IntermediateField.adjoin_le_iff]
            intro z hz
            rw [Set.mem_singleton_iff] at hz
            rwa [hz]
          exact hle hy
      let eEquiv : S ≃ₗ[F₀] Snext :=
        { toFun := fun y => ⟨y.1, (hEq y.1).mp y.2⟩
          invFun := fun y => ⟨y.1, (hEq y.1).mpr y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have : Module.Finite F₀ Snext := Module.Finite.trans Sprev Snext
      have hfinS : Module.Finite F₀ S := Module.Finite.equiv eEquiv.symm
      have hdimS : Module.finrank F₀ S = Module.finrank F₀ Snext := eEquiv.finrank_eq
      rw [← Module.finrank_mul_finrank F₀ Sprev Snext, hdim_prev] at hdimS
      rcases hdim_step with h1 | hp_eq
      · refine ⟨hfinS, d, by omega, ?_⟩
        rw [hdimS, h1, mul_one]
      · refine ⟨hfinS, d + 1, by omega, ?_⟩
        rw [hdimS, hp_eq, pow_succ]
  -- At n = N, S_N = ⊤
  obtain ⟨hfin_top, d, hd_le, hdim_top⟩ := hind N le_rfl
  let SN : IntermediateField F₀ K :=
    IntermediateField.adjoin F₀ { x : K | ∃ i : Fin N, i.val < N ∧ x = genericCoord p_Z i }
  have hSN_top : SN = ⊤ := adjoin_genericCoord_eq_top p N p_Z
  have eTop : SN ≃ₗ[F₀] K :=
    ((IntermediateField.equivOfEq hSN_top).trans IntermediateField.topEquiv).toLinearEquiv
  have : Module.Finite F₀ SN := hfin_top
  refine ⟨Module.Finite.equiv eTop, d, hd_le, ?_⟩
  rw [← eTop.finrank_eq, hdim_top]

end FrobeniusDegree

/-! ## Section 2: Dimension–Length Identity for Finite-Dimensional Local Algebras -/

section ArtinianLength

/-- For any commutative local ring `A` that is a finite-dimensional algebra over a field `κ`,
every `A`-module `M` that is finite-dimensional over `κ` (with `IsScalarTower κ A M`) has finite
length over `A`, and `Module.finrank κ M = (Module.length A M).toNat * Module.finrank κ (A ⧸ 𝔪)`. -/
theorem finrank_eq_length_mul_residue_finrank {κ A : Type*} [Field κ] [CommRing A] [IsLocalRing A]
    [Algebra κ A] [Module.Finite κ A] :
    Module.length A A ≠ ⊤ ∧
      Module.finrank κ A =
        (Module.length A A).toNat * Module.finrank κ (A ⧸ IsLocalRing.maximalIdeal A) := by
  let 𝔪 := IsLocalRing.maximalIdeal A
  let f : ℕ := Module.finrank κ (A ⧸ 𝔪)
  have hf_pos : 0 < f := by
    have : Nontrivial (A ⧸ 𝔪) :=
      Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.maximalIdeal.isMaximal A).ne_top
    have : Module.Finite κ (A ⧸ 𝔪) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ κ 𝔪).toLinearMap Ideal.Quotient.mk_surjective
    exact Module.finrank_pos
  have hlen_equiv : ∀ {M₁ M₂ : Type _} [AddCommGroup M₁] [Module A M₁]
      [AddCommGroup M₂] [Module A M₂] (e : M₁ ≃ₗ[A] M₂),
      Module.length A M₁ = Module.length A M₂ := fun {M₁ M₂} _ _ _ _ e => by
    let iso : Submodule A M₁ ≃o Submodule A M₂ :=
      { toFun := Submodule.map e.toLinearMap
        invFun := Submodule.map e.symm.toLinearMap
        left_inv := fun S => by ext x; simp
        right_inv := fun S => by ext x; simp
        map_rel_iff' := fun {S₁ S₂} => by
          constructor
          · intro h x hx
            have h1 := h (Submodule.mem_map_of_mem hx)
            rcases Submodule.mem_map.mp h1 with ⟨y, hy, hyx⟩
            rwa [← e.injective hyx]
          · intro h; exact Submodule.map_mono h }
    have hkd := Order.krullDim_eq_of_orderIso iso
    exact WithBot.coe_inj.mp (by rw [Module.coe_length, Module.coe_length, hkd])
  -- Prove by strong induction on finrank κ (A ⧸ I)
  have hind : ∀ (n : ℕ) (I : Ideal A), Module.finrank κ (A ⧸ I) = n →
      Module.length A (A ⧸ I) ≠ ⊤ ∧ Module.finrank κ (A ⧸ I) = (Module.length A (A ⧸ I)).toNat * f := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro I hdim
      have : Module.Finite κ (A ⧸ I) :=
        Module.Finite.of_surjective (Ideal.Quotient.mkₐ κ I).toLinearMap Ideal.Quotient.mk_surjective
      by_cases hI_top : I = ⊤
      · subst hI_top
        have : Subsingleton (A ⧸ (⊤ : Ideal A)) := Ideal.Quotient.subsingleton_iff.mpr rfl
        have hlen0 : Module.length A (A ⧸ (⊤ : Ideal A)) = 0 := Module.length_eq_zero_iff.mpr inferInstance
        rw [hlen0]
        simp [Module.finrank_zero_of_subsingleton]
      · have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_top
        have hn_pos : 0 < n := hdim ▸ Module.finrank_pos
        -- Find a minimal nonzero A-submodule of A ⧸ I of minimal positive κ-dimension
        have hex : ∃ d : ℕ, 0 < d ∧ ∃ N : Submodule A (A ⧸ I), Module.finrank κ N = d := by
          refine ⟨n, hn_pos, ⊤, ?_⟩
          have htop_eq : Module.finrank κ (⊤ : Submodule A (A ⧸ I)) = Module.finrank κ (A ⧸ I) :=
            ((Submodule.topEquiv (R := A) (M := A ⧸ I)).restrictScalars κ).finrank_eq
          rw [htop_eq, hdim]
        classical
        let d₀ := Nat.find hex
        obtain ⟨hd₀_pos, N, hN_dim⟩ := Nat.find_spec hex
        have hN_nontriv : Nontrivial N := by
          by_contra hsub
          rw [not_nontrivial_iff_subsingleton] at hsub
          have := Module.finrank_zero_of_subsingleton (R := κ) (M := N)
          omega
        -- Show N is a simple A-module
        have hN_simple : IsSimpleModule A N :=
          { exists_pair_ne := ⟨⊥, ⊤, bot_lt_top.ne⟩
            eq_bot_or_eq_top := fun K => by
              by_cases hK : K = ⊥
              · left; exact hK
              · right
                let K' : Submodule A (A ⧸ I) := K.map N.subtype
                let eK : K ≃ₗ[κ] K' :=
                  { toFun := fun y => ⟨y.1.1, Submodule.mem_map_of_mem y.2⟩
                    invFun := fun z =>
                      ⟨(Submodule.mem_map.mp z.2).choose, (Submodule.mem_map.mp z.2).choose_spec.1⟩
                    left_inv := fun y => by
                      apply Subtype.ext; apply Subtype.ext
                      exact (Submodule.mem_map.mp (Submodule.mem_map_of_mem (f := N.subtype) y.2)).choose_spec.2
                    right_inv := fun z => by
                      apply Subtype.ext
                      exact (Submodule.mem_map.mp z.2).choose_spec.2
                    map_add' := fun _ _ => rfl
                    map_smul' := fun _ _ => rfl }
                have hK'_eq : Module.finrank κ K' = Module.finrank κ K := eK.finrank_eq.symm
                have hK_nontriv : Nontrivial (K.restrictScalars κ) := by
                  rw [Submodule.nontrivial_iff_ne_bot]
                  intro hbot
                  apply hK
                  exact Submodule.ext fun y => by
                    change y ∈ K.restrictScalars κ ↔ y ∈ (⊥ : Submodule κ N)
                    rw [hbot]
                have hN_fin : Module.Finite κ (N.restrictScalars κ) := inferInstance
                have hN_fin' : Module.Finite κ N := hN_fin
                have hK_fin : Module.Finite κ (K.restrictScalars κ) := inferInstance
                have hK_pos : 0 < Module.finrank κ K := by
                  change 0 < Module.finrank κ (K.restrictScalars κ)
                  exact Module.finrank_pos (R := κ) (M := K.restrictScalars κ)
                have hle : d₀ ≤ Module.finrank κ K' := Nat.find_min' hex ⟨hK'_eq ▸ hK_pos, K', rfl⟩
                have hK_le_N : Module.finrank κ K ≤ Module.finrank κ N :=
                  Submodule.finrank_le (K.restrictScalars κ)
                have heq_dim : Module.finrank κ (K.restrictScalars κ) = Module.finrank κ N := by
                  change Module.finrank κ K = Module.finrank κ N; omega
                have htop_res : K.restrictScalars κ = ⊤ :=
                  Submodule.eq_top_of_finrank_eq heq_dim
                exact Submodule.ext fun y => by
                  change y ∈ K.restrictScalars κ ↔ y ∈ (⊤ : Submodule κ N)
                  rw [htop_res] }
        -- Since A is a local ring, N ≃ₗ[A] A ⧸ 𝔪 (hence finrank κ N = f and length A N = 1)
        obtain ⟨x, hx0⟩ := exists_ne (0 : N)
        let φx : A →ₗ[A] N := LinearMap.toSpanSingleton A N x
        have hφx_surj : Function.Surjective φx := by
          have hr : LinearMap.range φx ≠ ⊥ := by
            intro hbot
            have hmem : x ∈ LinearMap.range φx := ⟨1, by simp [φx]⟩
            rw [hbot] at hmem
            exact hx0 hmem
          have htop : LinearMap.range φx = ⊤ :=
            (hN_simple.eq_bot_or_eq_top (LinearMap.range φx)).resolve_left hr
          exact LinearMap.range_eq_top.mp htop
        let Kker : Ideal A := LinearMap.ker φx
        let eN : (A ⧸ Kker) ≃ₗ[A] N := φx.quotKerEquivOfSurjective hφx_surj
        have hker_max : Kker.IsMaximal := by
          rw [Ideal.isMaximal_iff]
          refine ⟨fun h1 => ?_, fun J y hKJ hyK hyJ => ?_⟩
          · have : φx 1 = 0 := LinearMap.mem_ker.mp h1
            simp [φx] at this
            exact hx0 this
          · have hφy_ne : φx y ≠ 0 := fun h0 => hyK (LinearMap.mem_ker.mpr h0)
            have hJ_im : Submodule.map φx J ≠ ⊥ := by
              intro hbot
              have hmem : φx y ∈ Submodule.map φx J := Submodule.mem_map_of_mem hyJ
              rw [hbot, Submodule.mem_bot] at hmem
              exact hφy_ne hmem
            have hJ_top : Submodule.map φx J = ⊤ :=
              (hN_simple.eq_bot_or_eq_top (Submodule.map φx J)).resolve_left hJ_im
            have hx_mem : φx 1 ∈ Submodule.map φx J := hJ_top.symm ▸ Submodule.mem_top
            rcases Submodule.mem_map.mp hx_mem with ⟨j, hjJ, hj1⟩
            have hdiff : j - 1 ∈ Kker := by
              rw [LinearMap.mem_ker, map_sub, hj1, sub_self]
            have h1J := J.sub_mem hjJ (hKJ hdiff)
            simpa using h1J
        have hker_eq : Kker = 𝔪 := IsLocalRing.eq_maximalIdeal hker_max
        let eN' : (A ⧸ 𝔪) ≃ₗ[κ] N :=
          ((Submodule.quotEquivOfEq _ _ hker_eq.symm).trans eN).restrictScalars κ
        have hN_f : Module.finrank κ N = f := eN'.finrank_eq.symm
        let J : Ideal A := N.comap (Submodule.mkQ I)
        have hIJ : I ≤ J := by
          intro a ha
          change Ideal.Quotient.mk I a ∈ N
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
          exact N.zero_mem
        let eQ : ((A ⧸ I) ⧸ N) ≃ₗ[A] (A ⧸ J) :=
          { toFun := Submodule.liftQ N (Submodule.liftQ I (Submodule.mkQ J) (fun a ha => by
              rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
              exact hIJ ha)) (fun y hy => by
              rcases Ideal.Quotient.mk_surjective y with ⟨a, rfl⟩
              rw [LinearMap.mem_ker]
              change Ideal.Quotient.mk J a = 0
              exact Ideal.Quotient.eq_zero_iff_mem.mpr hy)
            invFun := Submodule.liftQ J ((Submodule.mkQ N).comp (Submodule.mkQ I)) (fun a ha => by
              rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
                Submodule.Quotient.mk_eq_zero]
              exact ha)
            left_inv := fun z => by
              rcases Submodule.Quotient.mk_surjective N z with ⟨y, rfl⟩
              rcases Ideal.Quotient.mk_surjective y with ⟨a, rfl⟩
              rfl
            right_inv := fun z => by
              rcases Ideal.Quotient.mk_surjective z with ⟨a, rfl⟩
              rfl
            map_add' := fun _ _ => map_add _ _ _
            map_smul' := fun _ _ => map_smul _ _ _ }
        have hadd_dim : Module.finrank κ (A ⧸ J) + f = n := by
          have h1 := Submodule.finrank_quotient_add_finrank (N.restrictScalars κ)
          have hres_eq : Module.finrank κ (N.restrictScalars κ) = Module.finrank κ N := rfl
          rw [hres_eq,
            show Module.finrank κ ((A ⧸ I) ⧸ N.restrictScalars κ) = Module.finrank κ (A ⧸ J) from
              (eQ.restrictScalars κ).finrank_eq, hN_f, hdim] at h1
          exact h1
        have hJ_lt : Module.finrank κ (A ⧸ J) < n := by omega
        obtain ⟨hJ_fin, hJ_dim⟩ := ih (Module.finrank κ (A ⧸ J)) hJ_lt J rfl
        have hlen_exact : Module.length A (A ⧸ I) = Module.length A N + Module.length A ((A ⧸ I) ⧸ N) :=
          Module.length_eq_add_of_exact N.subtype (Submodule.mkQ N) Subtype.val_injective
            (Submodule.mkQ_surjective N) (LinearMap.exact_subtype_mkQ N)
        have hlen_N : Module.length A N = 1 := Module.length_eq_one_iff.mpr hN_simple
        have hlen_Q : Module.length A ((A ⧸ I) ⧸ N) = Module.length A (A ⧸ J) :=
          hlen_equiv eQ
        rw [hlen_exact, hlen_N, hlen_Q]
        refine ⟨by simp [hJ_fin], ?_⟩
        rw [ENat.toNat_add (by simp) hJ_fin, ENat.toNat_one, add_mul, one_mul, ← hJ_dim, hdim]
        omega
  have hbot : (A ⧸ (⊥ : Ideal A)) ≃ₗ[A] A := Submodule.quotEquivOfEqBot ⊥ rfl
  obtain ⟨hfin, hdim⟩ := hind (Module.finrank κ (A ⧸ (⊥ : Ideal A))) ⊥ rfl
  have hlen_eq : Module.length A (A ⧸ (⊥ : Ideal A)) = Module.length A A :=
    hlen_equiv hbot
  have hdim_eq : Module.finrank κ (A ⧸ (⊥ : Ideal A)) = Module.finrank κ A :=
    (hbot.restrictScalars κ).finrank_eq
  rw [hlen_eq] at hfin hdim
  rw [hdim_eq] at hdim
  exact ⟨hfin, hdim⟩

end ArtinianLength

/-! ## Section 3: Main Theorem — Full Unconditional Lemma 2.1 (`modp:chow`) -/

section UniversalModPChow

private def liftFractionQuot {R A : Type*} [CommRing R] [CommRing A]
    (P : Ideal R) [P.IsPrime] (ψ₁ : (R ⧸ P) →+* A)
    (h : ∀ y : nonZeroDivisors (R ⧸ P), IsUnit (ψ₁ y.1)) :
    FractionRing (R ⧸ P) →+* A :=
  IsLocalization.lift (M := nonZeroDivisors (R ⧸ P)) (S := FractionRing (R ⧸ P)) h

private def liftFractionQuot_toFrac {R : Type*} [CommRing R]
    (P : Ideal R) [P.IsPrime] : (R ⧸ P) →+* FractionRing (R ⧸ P) :=
  algebraMap (R ⧸ P) (FractionRing (R ⧸ P))

private lemma liftFractionQuot_eq {R A : Type*} [CommRing R] [CommRing A]
    (P : Ideal R) [P.IsPrime] (ψ₁ : (R ⧸ P) →+* A)
    (h : ∀ y : nonZeroDivisors (R ⧸ P), IsUnit (ψ₁ y.1)) (x : R ⧸ P) :
    liftFractionQuot P ψ₁ h (liftFractionQuot_toFrac P x) = ψ₁ x :=
  IsLocalization.lift_eq h x

private lemma liftFractionQuot_clear_denom {R : Type*} [CommRing R]
    (P : Ideal R) [P.IsPrime] (x : FractionRing (R ⧸ P)) :
    ∃ (num den : R), den ∉ P ∧
      x * liftFractionQuot_toFrac P (Ideal.Quotient.mk P den) =
        liftFractionQuot_toFrac P (Ideal.Quotient.mk P num) := by
  rcases IsLocalization.mk'_surjective (nonZeroDivisors (R ⧸ P)) x with ⟨⟨a, b⟩, hab⟩
  dsimp only at hab
  rcases Ideal.Quotient.mk_surjective a with ⟨num, rfl⟩
  rcases Ideal.Quotient.mk_surjective b.1 with ⟨den, hden⟩
  have hden_notP : den ∉ P := by
    intro hmem
    have : (b : R ⧸ P) = 0 := hden ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    exact (nonZeroDivisors.ne_zero b.2) this
  refine ⟨num, den, hden_notP, ?_⟩
  rw [← hab, hden, mul_comm]
  exact IsLocalization.mk'_spec' (FractionRing (R ⧸ P)) (Ideal.Quotient.mk P num) b

private lemma liftFractionQuot_toFrac_injective {R : Type*} [CommRing R]
    (P : Ideal R) [P.IsPrime] : Function.Injective (liftFractionQuot_toFrac P) :=
  IsFractionRing.injective (R ⧸ P) (FractionRing (R ⧸ P))

set_option maxHeartbeats 600000 in
/-- **Lemma 2.1 (`modp:chow`), complete unconditional commutative-algebraic theorem:**
Over any perfect field `k` of prime characteristic `p`, let `F_0, …, F_{N-1} ∈ k[u_0,…,u_{h-1}]`
be homogeneous forms of degree `d_0 ≥ 1` generating an ideal of height `≥ r` (without requiring
`p ∤ d_0`), let `p_Z ⊂ k[T_0,…,T_{N-1}]` be a prime of height `c`, `K = Frac(k[T] / p_Z)`,
`V ⊆ K^h` a `K`-subspace of codimension `s` (`e + s = h`) with basis `b`, and `P ⊂ K[ξ_0,…,ξ_{e-1}]`
any prime containing `universalPolyP p N h e p_Z V b F` with `P.height < r - c - s`.

Let `φ = MvPolynomial.map (frobenius K p)` and `Q₂ = (P.map φ).radical`. Then:
1. `Q₂` is prime with `Q₂.comap φ = P`, `Q₂.height = P.height`, and `universalPolyQ ∈ Q₂`.
2. For every `1 ≤ M ≤ p - 1`, `(universalPolyQ)^M ∉ (P.map φ) R_{0, Q₂}`.
3. In the Artinian local ring `A = Localization.AtPrime Q₂ ⧸ (P.map φ) R_{0, Q₂}`,
   `(p : ℕ∞) ≤ Module.length A A`, `Module.length A A ≠ ⊤`, and **`p ∣ (Module.length A A).toNat`**. -/
theorem modp_chow_universal_length_dvd {k : Type*} [Field k] [PerfectField k]
    (p N h e s r d₀ : ℕ) [Fact p.Prime] [CharP k p]
    (hd₀ : 1 ≤ d₀) (hes : e + s = h)
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k)
    (hF_hom : ∀ i, (F i).IsHomogeneous d₀)
    (hF_ht : (r : ℕ∞) ≤ (Ideal.span (Set.range F)).height)
    (P : Ideal (MvPolynomial (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))) [P.IsPrime]
    (hP_mem : universalPolyP p N h e p_Z V b F ∈ P)
    (hP_ht : P.height < ((r - p_Z.height.toNat - s : ℕ) : ℕ∞)) :
    let K := FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)
    letI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    let φ : MvPolynomial (Fin e) K →+* MvPolynomial (Fin e) K := MvPolynomial.map (frobenius K p)
    let Q₂ := (P.map φ).radical
    Q₂.IsPrime ∧ Q₂.comap φ = P ∧ Q₂.height = P.height ∧
      universalPolyQ p N h e p_Z V b F ∈ Q₂ ∧
      ∀ [Q₂.IsPrime],
        letI : CommRing (Localization.AtPrime Q₂) := inferInstance
        (∀ M : ℕ, 1 ≤ M → M ≤ p - 1 →
          algebraMap (MvPolynomial (Fin e) K) (Localization.AtPrime Q₂)
            ((universalPolyQ p N h e p_Z V b F) ^ M) ∉
              (P.map φ).map (algebraMap (MvPolynomial (Fin e) K) (Localization.AtPrime Q₂))) ∧
        let A := Localization.AtPrime Q₂ ⧸
          (P.map φ).map (algebraMap (MvPolynomial (Fin e) K) (Localization.AtPrime Q₂))
        (p : ℕ∞) ≤ Module.length A A ∧
          Module.length A A ≠ ⊤ ∧
          p ∣ (Module.length A A).toNat := by
  intro K
  let : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  let R₀ := MvPolynomial (Fin e) K
  let φ : R₀ →+* R₀ := MvPolynomial.map (frobenius K p)
  let Q₂ := (P.map φ).radical
  let Q := universalPolyQ p N h e p_Z V b F
  have hp : p.Prime := Fact.out
  have : CharP R₀ p := charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin e) K) p
  -- Every `f^p` lies in `range φ`
  have hpow_range : ∀ f : R₀, ∃ u : R₀, φ u = f ^ p := by
    intro f
    refine ⟨∑ m ∈ f.support, MvPolynomial.monomial (p • m) (f.coeff m), ?_⟩
    conv_rhs => rw [f.as_sum]
    rw [map_sum, sum_pow_char]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.map_monomial, MvPolynomial.monomial_pow, frobenius_def]
  have hpow_range_iter : ∀ (n : ℕ) (f : R₀), 1 ≤ n → ∃ u : R₀, φ u = f ^ (p ^ n) := by
    intro n f hn
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_succ, pow_mul]
    exact hpow_range (f ^ (p ^ n'))
  have hcomap_eq : (P.map φ).comap φ = P :=
    ideal_comap_map_mvPolynomial_of_fieldHom (frobenius K p) P
  -- Step 1: Q₂ is prime, Q₂.comap φ = P, Q₂.height = P.height, Q ∈ Q₂
  have hQ₂_prime : Q₂.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : R₀) ∈ Q₂ := htop.symm ▸ Submodule.mem_top
      obtain ⟨n, hn⟩ := h1
      rw [one_pow] at hn
      have h1P : (1 : R₀) ∈ P := by
        rw [← hcomap_eq, Ideal.mem_comap, map_one]; exact hn
      exact (Ideal.IsPrime.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)
    · intro a b hab
      obtain ⟨n, hn⟩ := hab
      have hp_ge2 : 2 ≤ p := hp.two_le
      have hle_pow : n ≤ p ^ (n + 1) := by
        have : n < 2 ^ (n + 1) := Nat.lt_of_lt_of_le (Nat.lt_pow_self (by omega))
          (Nat.pow_le_pow_right (by omega) (by omega))
        exact le_trans (le_of_lt this) (Nat.pow_le_pow_left hp_ge2 (n + 1))
      have hpow_mem : (a * b) ^ (p ^ (n + 1)) ∈ P.map φ := by
        have hsub : p ^ (n + 1) = n + (p ^ (n + 1) - n) := by omega
        rw [hsub, pow_add]
        exact Ideal.mul_mem_right _ _ hn
      obtain ⟨ua, hua⟩ := hpow_range_iter (n + 1) a (by omega)
      obtain ⟨ub, hub⟩ := hpow_range_iter (n + 1) b (by omega)
      have hmul_in : ua * ub ∈ P := by
        rw [← hcomap_eq, Ideal.mem_comap, map_mul, hua, hub, ← mul_pow]
        exact hpow_mem
      rcases Ideal.IsPrime.mem_or_mem inferInstance hmul_in with haP | hbP
      · left; exact ⟨p ^ (n + 1), hua ▸ Ideal.mem_map_of_mem φ haP⟩
      · right; exact ⟨p ^ (n + 1), hub ▸ Ideal.mem_map_of_mem φ hbP⟩
  have hQ₂_comap : Q₂.comap φ = P := by
    refine le_antisymm ?_ (Ideal.le_comap_of_map_le Ideal.le_radical)
    intro f hf
    obtain ⟨n, hn⟩ := hf
    have : f ^ n ∈ P := by
      rw [← hcomap_eq, Ideal.mem_comap, map_pow]; exact hn
    exact Ideal.IsPrime.mem_of_pow_mem inferInstance n this
  have hQ₂_ht : Q₂.height = P.height := by
    have hle1 : P.height ≤ Q₂.height :=
      (ideal_height_le_map_fieldHom (frobenius K p) P).trans (Ideal.height_mono Ideal.le_radical)
    have hle2 : Q₂.height ≤ P.height := by
      rw [PrimeSpectrum.height_eq_orderHeight ⟨Q₂, hQ₂_prime⟩,
        PrimeSpectrum.height_eq_orderHeight ⟨P, inferInstance⟩,
        Order.height_eq_iSup_last_eq, Order.height_eq_iSup_last_eq]
      refine iSup_le fun s => iSup_le fun hs => ?_
      let s' : LTSeries (PrimeSpectrum R₀) :=
        { length := s.length
          toFun := fun i => ⟨(s i).asIdeal.comap φ, Ideal.IsPrime.comap φ⟩
          step := fun i => by
            have hlt : (s i.castSucc).asIdeal < (s i.succ).asIdeal := s.step i
            change (s i.castSucc).asIdeal.comap φ < (s i.succ).asIdeal.comap φ
            refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq => hlt.ne (le_antisymm hlt.le ?_)
            intro f hf
            obtain ⟨u, hu⟩ := hpow_range f
            have hu_in : u ∈ (s i.succ).asIdeal.comap φ := by
              rw [Ideal.mem_comap, hu]
              exact Ideal.pow_mem_of_mem _ hf p hp.pos
            rw [← heq] at hu_in
            have hfp : f ^ p ∈ (s i.castSucc).asIdeal := hu ▸ hu_in
            exact (s i.castSucc).isPrime.mem_of_pow_mem p hfp }
      have hs'_last : s'.last = ⟨P, inferInstance⟩ := by
        ext x
        change x ∈ (s.last).asIdeal.comap φ ↔ x ∈ P
        rw [hs, hQ₂_comap]
      exact le_iSup_of_le s' (le_iSup_of_le hs'_last le_rfl)
    exact le_antisymm hle2 hle1
  have hQ_in_Q₂ : Q ∈ Q₂ := by
    refine ⟨p, ?_⟩
    rw [← mvPolynomial_map_frobenius_universalPolyP p N h e p_Z V b F]
    exact Ideal.mem_map_of_mem φ hP_mem
  refine ⟨hQ₂_prime, hQ₂_comap, hQ₂_ht, hQ_in_Q₂, ?_⟩
  intro _
  -- Step 2: Frobenius-transported derivations preserving P.map φ with ht(H_j) ≥ r - c - s > ht(Q₂)
  obtain ⟨D, hD_ht⟩ := exists_derivations_universalPolyQ_height p N h e s r d₀ hd₀ hes p_Z V b F
    hF_hom hF_ht
  let m : ℕ := N - p_Z.height.toNat
  let Dint : Fin m → Derivation k R₀ R₀ := fun j => mvPolynomialCoeffDerivation (D j)
  have hDint_pres : ∀ j : Fin m, ∀ g ∈ P.map φ, Dint j g ∈ P.map φ := by
    intro j g hg
    change mvPolynomialCoeffDerivation (D j) g ∈ P.map φ
    rw [Ideal.map] at hg
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
      rw [map_add]; exact Ideal.add_mem _ ha hb) (fun a b hb_mem hb => ?_) hg
    · rintro _ ⟨u, _, rfl⟩
      rw [mvPolynomialCoeffDerivation_map_frobenius p (D j) u]
      exact Ideal.zero_mem _
    · change mvPolynomialCoeffDerivation (D j) (a * b) ∈ P.map φ
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hb) (Ideal.mul_mem_right _ _ hb_mem)
  have hH_ht : Q₂.height < (Ideal.span (Set.range fun j : Fin m => Dint j Q)).height := by
    rw [hQ₂_ht]
    exact lt_of_lt_of_le hP_ht hD_ht
  have hH_not_le : ¬ Ideal.span (Set.range fun j : Fin m => Dint j Q) ≤ Q₂ := by
    intro hle
    exact not_le_of_gt hH_ht (Ideal.height_mono hle)
  have hpow_not : ∀ M : ℕ, 1 ≤ M → M ≤ p - 1 →
      algebraMap R₀ (Localization.AtPrime Q₂) (Q ^ M) ∉
        (P.map φ).map (algebraMap R₀ (Localization.AtPrime Q₂)) :=
    fun M hM1 hMp =>
      modp_derivation_pow_not_mem p m (P.map φ) Q₂ Ideal.le_radical Q Dint hDint_pres hH_not_le M hM1 hMp
  -- Step 3: Local length ≥ p and implication `ℓ ∣ p^d → p ∣ ℓ`
  have ⟨hlen_ge, hlen_imp⟩ :=
    modp_chow_local_length_dvd p m (P.map φ) Q₂ Ideal.le_radical Q hQ_in_Q₂ Dint hDint_pres hH_not_le
  -- Step 4: Construct the κ(P)-algebra structure on A and show finrank κ(P) A = p ^ d
  let : CommRing (Localization.AtPrime Q₂) := inferInstance
  let A := Localization.AtPrime Q₂ ⧸ (P.map φ).map (algebraMap R₀ (Localization.AtPrime Q₂))
  have hmap_le : (P.map φ).map (algebraMap R₀ (Localization.AtPrime Q₂)) ≤
      IsLocalRing.maximalIdeal (Localization.AtPrime Q₂) := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q₂ x]
    exact Ideal.le_radical hx
  have hmap_ne_top : (P.map φ).map (algebraMap R₀ (Localization.AtPrime Q₂)) ≠ ⊤ := by
    intro htop
    rw [htop] at hmap_le
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_unique hmap_le)
  have : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hmap_ne_top
  have : IsLocalRing A :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  -- Factor R₀ --φ--> R₀ --algebraMap--> R_{0, Q₂} --mk--> A through κ(P) = FractionRing (R₀ ⧸ P)
  let mkA : R₀ →+* A :=
    (Ideal.Quotient.mk ((P.map φ).map (algebraMap R₀ (Localization.AtPrime Q₂)))).comp
      (algebraMap R₀ (Localization.AtPrime Q₂))
  let ψ₀ : R₀ →+* A := mkA.comp φ
  have hψ₀_P : P ≤ RingHom.ker ψ₀ := by
    intro x hx
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk _ (algebraMap R₀ (Localization.AtPrime Q₂) (φ x)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem φ hx)
  let ψ₁ : (R₀ ⧸ P) →+* A := Ideal.Quotient.lift P ψ₀ (fun x hx => hψ₀_P hx)
  have hψ₁_unit : ∀ y : nonZeroDivisors (R₀ ⧸ P), IsUnit (ψ₁ y.1) := by
    intro y
    rcases Ideal.Quotient.mk_surjective y.1 with ⟨u, hu⟩
    have hu_notP : u ∉ P := by
      intro huP
      have hy0 : (y : R₀ ⧸ P) = 0 := by
        rw [← hu]; exact Ideal.Quotient.eq_zero_iff_mem.mpr huP
      exact (nonZeroDivisors.ne_zero y.2) hy0
    have hφu_notQ₂ : φ u ∉ Q₂ := by
      intro hmem
      exact hu_notP (hQ₂_comap ▸ hmem)
    have hloc_unit : IsUnit (algebraMap R₀ (Localization.AtPrime Q₂) (φ u)) :=
      IsLocalization.map_units (M := Q₂.primeCompl) (Localization.AtPrime Q₂) ⟨φ u, hφu_notQ₂⟩
    have : ψ₁ y.1 = Ideal.Quotient.mk _ (algebraMap R₀ (Localization.AtPrime Q₂) (φ u)) := by
      rw [← hu]; rfl
    rw [this]
    exact hloc_unit.map (Ideal.Quotient.mk _)
  let κ := FractionRing (R₀ ⧸ P)
  let ψ : κ →+* A := liftFractionQuot P ψ₁ hψ₁_unit
  let : Algebra κ A := ψ.toAlgebra
  -- Get finite F₀-basis of K of size p ^ d
  let F₀ : Subfield K := (frobenius K p).fieldRange
  obtain ⟨hfinK, d, _, hdimK⟩ := frobenius_fieldRange_finrank_pow p N p_Z
  have : Module.Finite F₀ K := hfinK
  let B : Module.Basis (Fin (p ^ d)) F₀ K :=
    (Module.finBasis F₀ K).reindex (finCongr hdimK)
  -- Recover the preimage under frobenius K p : K → F₀
  have hfrob_bij : Function.Bijective (fun c : K => (⟨frobenius K p c, ⟨c, rfl⟩⟩ : F₀)) := by
    refine ⟨fun c₁ c₂ h => ?_, fun ⟨y, c, hc⟩ => ⟨c, Subtype.ext hc⟩⟩
    exact (frobenius_inj K p) (congrArg Subtype.val h)
  let frobHom : K →+* F₀ :=
    { toFun := fun c => ⟨frobenius K p c, ⟨c, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x y) }
  let frobEquiv : K ≃+* F₀ := RingEquiv.ofBijective frobHom hfrob_bij
  -- Coordinate functions coord i : R₀ → R₀ expressing every g ∈ R₀ uniquely as ∑ i, φ(coord i g) * C(B i)
  let coord : Fin (p ^ d) → MvPolynomial (Fin e) K → MvPolynomial (Fin e) K := fun i g =>
    ∑ m ∈ g.support, MvPolynomial.monomial m (frobEquiv.symm (B.repr (g.coeff m) i))
  have hcoord_coeff : ∀ i (g : MvPolynomial (Fin e) K) m,
      (coord i g).coeff m = frobEquiv.symm (B.repr (g.coeff m) i) := by
    intro i g m
    dsimp only [coord]
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ g.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm; simp [hbm.symm]
      · intro h; exact absurd hm h
    · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero, FunLike.coe_zero, Pi.zero_apply, map_zero]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbm : b ≠ m := fun h => hm (h ▸ hb)
      simp [hbm.symm]
  have hcoord_sum : ∀ g : MvPolynomial (Fin e) K,
      ∑ i : Fin (p ^ d), φ (coord i g) * MvPolynomial.C (B i) = g := by
    intro g
    ext m
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ i : Fin (p ^ d),
        (φ (coord i g) * MvPolynomial.C (B i) : MvPolynomial (Fin e) K).coeff m =
          (B.repr (g.coeff m) i : K) * B i := by
      intro i
      rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm (B i)]
      have hφc : (φ (coord i g) : MvPolynomial (Fin e) K).coeff m =
          frobenius K p ((coord i g).coeff m) := by
        dsimp only [φ]; exact MvPolynomial.coeff_map (frobenius K p) (coord i g) m
      rw [hφc, hcoord_coeff]
      have hfv : frobenius K p (frobEquiv.symm (B.repr (g.coeff m) i)) =
          (B.repr (g.coeff m) i : K) := by
        have := frobEquiv.apply_symm_apply (B.repr (g.coeff m) i)
        exact congrArg Subtype.val this
      rw [hfv]
    simp_rw [hterm]
    exact B.sum_repr (g.coeff m)
  have hcoord_add : ∀ i (g₁ g₂ : MvPolynomial (Fin e) K),
      coord i (g₁ + g₂) = coord i g₁ + coord i g₂ := by
    intro i g₁ g₂
    ext m
    have hadd : ∀ (x y : MvPolynomial (Fin e) K), (x + y).coeff m = x.coeff m + y.coeff m :=
      fun x y => MvPolynomial.coeffAddMonoidHom m |>.map_add x y
    rw [hadd, hcoord_coeff, hcoord_coeff, hcoord_coeff, hadd, map_add, FunLike.coe_add,
      Pi.add_apply, map_add]
  have hcoord_mul_φ : ∀ i (u g : MvPolynomial (Fin e) K), coord i (φ u * g) = u * coord i g := by
    intro i u g
    ext m
    rw [hcoord_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    have hφc : ∀ x, (φ u : MvPolynomial (Fin e) K).coeff x = frobenius K p (u.coeff x) := by
      intro x; dsimp only [φ]; exact MvPolynomial.coeff_map (frobenius K p) u x
    simp_rw [hφc, hcoord_coeff]
    rw [map_sum]
    have hsum_apply : ∀ (s : Finset ((Fin e →₀ ℕ) × (Fin e →₀ ℕ)))
        (f : (Fin e →₀ ℕ) × (Fin e →₀ ℕ) → Fin (p ^ d) →₀ F₀),
        (∑ xy ∈ s, f xy) i = ∑ xy ∈ s, f xy i := by
      classical
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]
    rw [hsum_apply, map_sum]
    refine Finset.sum_congr rfl fun xy _ => ?_
    have hsm : frobenius K p (u.coeff xy.1) * g.coeff xy.2 =
        frobEquiv (u.coeff xy.1) • g.coeff xy.2 := rfl
    rw [hsm, map_smul, smul_apply, smul_eq_mul, map_mul, frobEquiv.symm_apply_apply]
  have hcoord_zero : ∀ i, coord i 0 = 0 := by
    intro i; ext m; simp [hcoord_coeff]
  have hcoord_mem_P : ∀ i g, g ∈ P.map φ → coord i g ∈ P := by
    intro i g hg
    rw [Ideal.map, Submodule.mem_span_set] at hg
    rcases hg with ⟨c, hc_supp, rfl⟩
    rw [Finsupp.sum]
    have hsum_coord : ∀ (s : Finset R₀) (f : R₀ → R₀),
        coord i (∑ x ∈ s, f x) = ∑ x ∈ s, coord i (f x) := by
      classical
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [hcoord_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, hcoord_add, Finset.sum_insert ha, ih]
    rw [hsum_coord]
    refine P.sum_mem fun x hx => ?_
    rcases hc_supp hx with ⟨u, huP, rfl⟩
    change coord i (c (φ u) * φ u) ∈ P
    rw [mul_comm, hcoord_mul_φ]
    exact P.mul_mem_right _ huP
  -- Show `e i = mkA (C (B i))` forms a κ-basis of A of size p ^ d
  let eVec : Fin (p ^ d) → A := fun i => mkA (MvPolynomial.C (B i))
  have hψ_mk : ∀ u : R₀, ψ (liftFractionQuot_toFrac P (Ideal.Quotient.mk P u)) = mkA (φ u) := by
    intro u
    exact liftFractionQuot_eq P ψ₁ hψ₁_unit (Ideal.Quotient.mk P u)
  have hspan : Submodule.span κ (Set.range eVec) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    rcases Ideal.Quotient.mk_surjective a with ⟨z, rfl⟩
    rcases IsLocalization.mk'_surjective Q₂.primeCompl z with ⟨⟨f, s⟩, rfl⟩
    dsimp only
    -- s.1 ∉ Q₂ ⇒ s.1 ^ p = φ u with u ∉ P
    obtain ⟨u, hu⟩ := hpow_range s.1
    have hu_notP : u ∉ P := by
      intro huP
      have hsp_in : s.1 ^ p ∈ Q₂ := Ideal.le_radical (hu ▸ Ideal.mem_map_of_mem φ huP)
      exact s.2 (hQ₂_prime.mem_of_pow_mem p hsp_in)
    have hu_nzd : Ideal.Quotient.mk P u ∈ nonZeroDivisors (R₀ ⧸ P) := by
      rw [mem_nonZeroDivisors_iff_ne_zero, ne_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact hu_notP
    -- Expand g = f * s^(p - 1) = ∑ i, φ(coord i g) * C(B i)
    let g : R₀ := f * s.1 ^ (p - 1)
    let φu_sub : Q₂.primeCompl := ⟨φ u, fun hm => hu_notP (hQ₂_comap ▸ hm)⟩
    have hcoeff_smul : ∀ i : Fin (p ^ d),
        (IsLocalization.mk' κ (Ideal.Quotient.mk P (coord i g)) ⟨Ideal.Quotient.mk P u, hu_nzd⟩) • eVec i =
          Ideal.Quotient.mk _ (IsLocalization.mk' (Localization.AtPrime Q₂)
            (φ (coord i g) * MvPolynomial.C (B i)) φu_sub) := by
      intro i
      change ψ (IsLocalization.mk' κ (Ideal.Quotient.mk P (coord i g))
        ⟨Ideal.Quotient.mk P u, hu_nzd⟩) * mkA (MvPolynomial.C (B i)) = _
      have hmul_u :
          mkA (φ u) *
            (ψ (IsLocalization.mk' κ (Ideal.Quotient.mk P (coord i g))
              ⟨Ideal.Quotient.mk P u, hu_nzd⟩) * mkA (MvPolynomial.C (B i))) =
          mkA (φ u) *
            Ideal.Quotient.mk _ (IsLocalization.mk' (Localization.AtPrime Q₂)
              (φ (coord i g) * MvPolynomial.C (B i)) φu_sub) := by
        have hL : mkA (φ u) * ψ (IsLocalization.mk' κ (Ideal.Quotient.mk P (coord i g))
            ⟨Ideal.Quotient.mk P u, hu_nzd⟩) = mkA (φ (coord i g)) := by
          rw [← hψ_mk u, ← map_mul]
          have hspec : liftFractionQuot_toFrac P (Ideal.Quotient.mk P u) *
              IsLocalization.mk' κ (Ideal.Quotient.mk P (coord i g)) ⟨Ideal.Quotient.mk P u, hu_nzd⟩ =
              liftFractionQuot_toFrac P (Ideal.Quotient.mk P (coord i g)) :=
            IsLocalization.mk'_spec' κ (Ideal.Quotient.mk P (coord i g)) ⟨Ideal.Quotient.mk P u, hu_nzd⟩
          rw [hspec, hψ_mk]
        have hR : mkA (φ u) *
            Ideal.Quotient.mk _ (IsLocalization.mk' (Localization.AtPrime Q₂)
              (φ (coord i g) * MvPolynomial.C (B i)) φu_sub) =
            mkA (φ (coord i g) * MvPolynomial.C (B i)) := by
          change Ideal.Quotient.mk _ (algebraMap R₀ (Localization.AtPrime Q₂) φu_sub.1) * _ = _
          rw [← map_mul,
            IsLocalization.mk'_spec' (Localization.AtPrime Q₂) (φ (coord i g) * MvPolynomial.C (B i)) φu_sub]
          rfl
        rw [← mul_assoc, hL, hR, map_mul]
      have hunit_φu : IsUnit (mkA (φ u)) := by
        have h1 : IsUnit (algebraMap R₀ (Localization.AtPrime Q₂) (φ u)) :=
          IsLocalization.map_units (M := Q₂.primeCompl) (Localization.AtPrime Q₂) φu_sub
        exact h1.map (Ideal.Quotient.mk _)
      exact hunit_φu.mul_left_cancel hmul_u
    have ha_eq :
        Ideal.Quotient.mk ((P.map φ).map (algebraMap R₀ (Localization.AtPrime Q₂)))
          (IsLocalization.mk' (Localization.AtPrime Q₂) f s) =
        ∑ i : Fin (p ^ d),
          (IsLocalization.mk' κ (Ideal.Quotient.mk P (coord i g)) ⟨Ideal.Quotient.mk P u, hu_nzd⟩) •
            eVec i := by
      simp_rw [hcoeff_smul]
      rw [← map_sum]
      congr 1
      have hsum_mk' :
          ∑ i : Fin (p ^ d),
            IsLocalization.mk' (Localization.AtPrime Q₂) (φ (coord i g) * MvPolynomial.C (B i))
              φu_sub =
          IsLocalization.mk' (Localization.AtPrime Q₂)
            (∑ i : Fin (p ^ d), φ (coord i g) * MvPolynomial.C (B i))
            φu_sub := by
        have hunit := IsLocalization.map_units (M := Q₂.primeCompl) (Localization.AtPrime Q₂) φu_sub
        apply hunit.mul_left_cancel
        rw [Finset.mul_sum, IsLocalization.mk'_spec' (S := Localization.AtPrime Q₂), map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact IsLocalization.mk'_spec' (S := Localization.AtPrime Q₂) _ _
      rw [hsum_mk', hcoord_sum g]
      rw [IsLocalization.mk'_eq_iff_eq]
      congr 1
      change φ u * f = s.1 * (f * s.1 ^ (p - 1))
      rw [hu, mul_comm s.1, mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.pos, mul_comm]
    rw [ha_eq]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hlin : LinearIndependent κ eVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- Clear denominators of c : Fin (p^d) → κ in R₀ ⧸ P
    have hclear : ∀ i : Fin (p ^ d), ∃ (num : R₀) (den : R₀),
        den ∉ P ∧
        c i * liftFractionQuot_toFrac P (Ideal.Quotient.mk P den) =
          liftFractionQuot_toFrac P (Ideal.Quotient.mk P num) := fun i =>
      liftFractionQuot_clear_denom P (c i)
    choose num den hden_notP hcden using hclear
    let Dprod : R₀ := ∏ j : Fin (p ^ d), den j
    have hD_notP : Dprod ∉ P := by
      intro hmem
      have := ‹P.IsPrime›.prod_mem_iff.mp hmem
      rcases this with ⟨j, _, hj⟩
      exact hden_notP j hj
    let a : Fin (p ^ d) → R₀ := fun i =>
      num i * ∏ j ∈ Finset.univ.erase i, den j
    have hca : ∀ i : Fin (p ^ d),
        c i * liftFractionQuot_toFrac P (Ideal.Quotient.mk P Dprod) =
          liftFractionQuot_toFrac P (Ideal.Quotient.mk P (a i)) := by
      intro i
      have hsplit : Dprod = den i * ∏ j ∈ Finset.univ.erase i, den j :=
        (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ i)).symm
      rw [hsplit, map_mul, map_mul, ← mul_assoc, hcden i, ← map_mul, ← map_mul]
    have hsum_zero : mkA (∑ i : Fin (p ^ d), φ (a i) * MvPolynomial.C (B i)) = 0 := by
      let d_κ : κ := liftFractionQuot_toFrac P (Ideal.Quotient.mk P Dprod)
      have h1 : ψ d_κ * (∑ i : Fin (p ^ d), c i • eVec i) = 0 := by
        rw [hc, mul_zero]
      rw [Finset.mul_sum] at h1
      have h2 : ∑ i : Fin (p ^ d), ψ d_κ * (c i • eVec i) =
          mkA (∑ i : Fin (p ^ d), φ (a i) * MvPolynomial.C (B i)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change ψ d_κ * (ψ (c i) * mkA (MvPolynomial.C (B i))) = mkA (φ (a i) * MvPolynomial.C (B i))
        rw [← mul_assoc, ← map_mul, mul_comm d_κ (c i)]
        have hca' : c i * d_κ = liftFractionQuot_toFrac P (Ideal.Quotient.mk P (a i)) := hca i
        rw [hca', hψ_mk, ← map_mul]
      rwa [h2] at h1
    -- Translate hsum_zero to membership in (P.map φ).map algebraMap
    rw [show mkA (∑ i : Fin (p ^ d), φ (a i) * MvPolynomial.C (B i)) =
        Ideal.Quotient.mk _ (algebraMap R₀ (Localization.AtPrime Q₂)
          (∑ i : Fin (p ^ d), φ (a i) * MvPolynomial.C (B i))) from rfl,
      Ideal.Quotient.eq_zero_iff_mem,
      IsLocalization.mem_map_algebraMap_iff Q₂.primeCompl (Localization.AtPrime Q₂)] at hsum_zero
    rcases hsum_zero with ⟨⟨⟨f, hf⟩, s⟩, hloc⟩
    have hsf : (s : R₀) * ∑ i : Fin (p ^ d), φ (a i) * MvPolynomial.C (B i) = f := by
      have hinj := IsLocalization.injective (Localization.AtPrime Q₂) Q₂.primeCompl_le_nonZeroDivisors
      apply hinj
      rw [map_mul, mul_comm]
      exact hloc
    have hs_mem : (s : R₀) * ∑ i : Fin (p ^ d), φ (a i) * MvPolynomial.C (B i) ∈ P.map φ :=
      hsf ▸ hf
    -- Multiply by s^(p-1) to get φ u * ∑ i, φ(a i) * C(B i) ∈ P.map φ with u ∉ P
    obtain ⟨u, hu⟩ := hpow_range s.1
    have hu_notP : u ∉ P := by
      intro huP
      have hsp_in : s.1 ^ p ∈ Q₂ := Ideal.le_radical (hu ▸ Ideal.mem_map_of_mem φ huP)
      exact s.2 (hQ₂_prime.mem_of_pow_mem p hsp_in)
    have hφu_mem : ∑ i : Fin (p ^ d), φ (u * a i) * MvPolynomial.C (B i) ∈ P.map φ := by
      have heq : ∑ i : Fin (p ^ d), φ (u * a i) * MvPolynomial.C (B i) =
          s.1 ^ (p - 1) * ((s : R₀) * ∑ i : Fin (p ^ d), φ (a i) * MvPolynomial.C (B i)) := by
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.pos, ← hu, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, mul_assoc]
      rw [heq]
      exact (P.map φ).mul_mem_left _ hs_mem
    -- Extract coordinate i: coord i (∑ j, φ(u * a j) * C(B j)) = u * a i ∈ P
    intro i
    have hcoord_eval : coord i (∑ j : Fin (p ^ d), φ (u * a j) * MvPolynomial.C (B j)) = u * a i := by
      ext m
      rw [hcoord_coeff, MvPolynomial.coeff_sum]
      have hcoeff_term : ∀ j : Fin (p ^ d),
          (φ (u * a j) * MvPolynomial.C (B j) : MvPolynomial (Fin e) K).coeff m =
            frobEquiv ((u * a j : MvPolynomial (Fin e) K).coeff m) • B j := by
        intro j
        rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm (B j)]
        have hφc : (φ (u * a j) : MvPolynomial (Fin e) K).coeff m =
            frobenius K p ((u * a j : MvPolynomial (Fin e) K).coeff m) := by
          dsimp only [φ]; exact MvPolynomial.coeff_map (frobenius K p) (u * a j) m
        rw [hφc]
        rfl
      simp_rw [hcoeff_term]
      rw [map_sum]
      have hsum_apply : ∀ (s : Finset (Fin (p ^ d))) (f : Fin (p ^ d) → Fin (p ^ d) →₀ F₀),
          (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := by
        classical
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert b s hb ih => rw [Finset.sum_insert hb, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert hb]
      rw [hsum_apply]
      rw [Finset.sum_eq_single i]
      · rw [map_smul, B.repr_self, smul_apply, Finsupp.single_eq_same, smul_eq_mul,
          mul_one, frobEquiv.symm_apply_apply]
      · intro j _ hji
        rw [map_smul, B.repr_self, smul_apply, Finsupp.single_eq_of_ne hji.symm, smul_zero]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    have hua_mem : u * a i ∈ P := hcoord_eval ▸ hcoord_mem_P i _ hφu_mem
    have ha_mem : a i ∈ P := (‹P.IsPrime›.mem_or_mem hua_mem).resolve_left hu_notP
    have hD_ne : liftFractionQuot_toFrac P (Ideal.Quotient.mk P Dprod) ≠ 0 := by
      intro h0
      have hmk0 : Ideal.Quotient.mk P Dprod = 0 :=
        liftFractionQuot_toFrac_injective P (by rw [h0, map_zero])
      exact hD_notP (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
    have hca0 : c i * liftFractionQuot_toFrac P (Ideal.Quotient.mk P Dprod) = 0 := by
      rw [hca i, Ideal.Quotient.eq_zero_iff_mem.mpr ha_mem, map_zero]
    exact (mul_eq_zero.mp hca0).resolve_right hD_ne
  let basisA : Module.Basis (Fin (p ^ d)) κ A := Module.Basis.mk hlin (le_of_eq hspan.symm)
  have : Module.Finite κ A := Module.Finite.of_basis basisA
  have hdimA : Module.finrank κ A = p ^ d := by
    rw [Module.finrank_eq_card_basis basisA, Fintype.card_fin]
  -- Step 5: Apply Artinian local length–dimension identity
  have ⟨hlen_ne_top, hdim_mul⟩ := finrank_eq_length_mul_residue_finrank (κ := κ) (A := A)
  have hlen_dvd_pow : (Module.length A A).toNat ∣ p ^ d := by
    refine ⟨Module.finrank κ (A ⧸ IsLocalRing.maximalIdeal A), ?_⟩
    rw [← hdimA, hdim_mul]
  have hlen_eq_coe : Module.length A A = ((Module.length A A).toNat : ℕ∞) :=
    (ENat.natCast_toNat hlen_ne_top).symm
  have hp_dvd : p ∣ (Module.length A A).toNat :=
    hlen_imp (Module.length A A).toNat d hlen_eq_coe hlen_dvd_pow
  exact ⟨hpow_not, hlen_ge, hlen_ne_top, hp_dvd⟩

end UniversalModPChow

/-! ## Section 4: Concrete Non-Vacuous Nonlinear Witness for Full Lemma 2.1 -/

section ConcreteWitness

/-- Non-vacuous nonlinear witness for `modp_chow_universal_length_dvd` (`p = 3`,
`k = AlgebraicClosure (ZMod 3)`, `N = h = e = 5`, `s = c = 0`, `d₀ = 2`, `r = 5`,
`F_i = X_i^2`, `p_Z = ⊥`, `V = ⊤`, and `P` any minimal prime of `(universalPolyP)`):
verifies `P.height < 5`, `Q_y^2 ∉ (P.map φ) R_{0, Q₂}`, and `3 ∣ (Module.length A A).toNat`. -/
theorem modp_chow_universal_witness :
    let k := AlgebraicClosure (ZMod 3)
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    letI : CharP k 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) k).injective 3
    let p_Z : Ideal (MvPolynomial (Fin 5) k) := ⊥
    let K := FractionRing (MvPolynomial (Fin 5) k ⧸ p_Z)
    letI : CharP K 3 := charP_of_injective_algebraMap (algebraMap k K).injective 3
    let V : Submodule K (Fin 5 → K) := ⊤
    let b : Module.Basis (Fin 5) K V := (Pi.basisFun K (Fin 5)).map (Submodule.topEquiv.symm)
    let F : Fin 5 → MvPolynomial (Fin 5) k := fun i => MvPolynomial.X i ^ 2
    let φ : MvPolynomial (Fin 5) K →+* MvPolynomial (Fin 5) K := MvPolynomial.map (frobenius K 3)
    ∃ (P : Ideal (MvPolynomial (Fin 5) K)),
      P.IsPrime ∧ universalPolyP 3 5 5 5 p_Z V b F ∈ P ∧ P.height < 5 ∧
      let Q₂ := (P.map φ).radical
      Q₂.IsPrime ∧
      ∀ [Q₂.IsPrime],
        letI : CommRing (Localization.AtPrime Q₂) := inferInstance
        algebraMap (MvPolynomial (Fin 5) K) (Localization.AtPrime Q₂)
          ((universalPolyQ 3 5 5 5 p_Z V b F) ^ 2) ∉
            (P.map φ).map (algebraMap (MvPolynomial (Fin 5) K) (Localization.AtPrime Q₂)) ∧
        let A := Localization.AtPrime Q₂ ⧸
          (P.map φ).map (algebraMap (MvPolynomial (Fin 5) K) (Localization.AtPrime Q₂))
        Module.length A A ≠ ⊤ ∧ 3 ∣ (Module.length A A).toNat := by
  intro k p_Z K V b F φ
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : CharP k 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) k).injective 3
  have : CharP K 3 := charP_of_injective_algebraMap (algebraMap k K).injective 3
  have : PerfectField k :=
    { separable_of_irreducible := fun {f} hf => by
        have hdeg : f.degree = 1 := IsAlgClosed.degree_eq_one_of_irreducible k hf
        have hnat : f.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
        have hderiv_ne : f.derivative ≠ 0 := by
          intro h0
          have hcoeff : f.coeff 1 = 0 := by
            have := congrArg (fun g : Polynomial k => g.coeff 0) h0
            simpa [Polynomial.coeff_derivative] using this
          have hlc : f.leadingCoeff = 0 := by rwa [Polynomial.leadingCoeff, hnat]
          exact hf.ne_zero (Polynomial.leadingCoeff_eq_zero.mp hlc)
        have hderiv_deg : f.derivative.natDegree = 0 := by
          have := Polynomial.natDegree_derivative_le f; omega
        have hderiv_eq : f.derivative = Polynomial.C (f.derivative.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero hderiv_deg
        have hc0 : f.derivative.coeff 0 ≠ 0 := fun h => hderiv_ne (by rw [hderiv_eq, h, map_zero])
        have hu : IsUnit f.derivative := by
          rw [hderiv_eq]; exact (IsUnit.mk0 _ hc0).map Polynomial.C
        exact ⟨0, ((hu.unit⁻¹ : (Polynomial k)ˣ) : Polynomial k), by
          rw [zero_mul, zero_add, hu.val_inv_mul]⟩ }
  have hF_hom : ∀ i : Fin 5, (F i).IsHomogeneous 2 := fun i => by
    simpa [F] using (MvPolynomial.isHomogeneous_X k i).pow 2
  have hirr_max : (irrelevantIdeal k 5).IsMaximal := by
    have hker : RingHom.ker (MvPolynomial.constantCoeff (R := k) (σ := Fin 5)) = irrelevantIdeal k 5 := by
      ext f; exact (mem_irrelevantIdeal_iff f).symm
    rw [← hker]
    exact RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨MvPolynomial.C c, by simp⟩)
  have hF_ht : (5 : ℕ∞) ≤ (Ideal.span (Set.range F)).height := by
    have hrad : (Ideal.span (Set.range F)).radical = irrelevantIdeal k 5 := by
      refine le_antisymm ?_ ?_
      · rw [hirr_max.isPrime.radical_le_iff, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact Ideal.pow_mem_of_mem (irrelevantIdeal k 5)
          (Ideal.subset_span (Set.mem_range_self i)) 2 (by decide)
      · rw [irrelevantIdeal, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨2, Ideal.subset_span (Set.mem_range_self i)⟩
    have hht_eq : (Ideal.span (Set.range F)).height = (irrelevantIdeal k 5).height := by
      have hmin : (Ideal.span (Set.range F)).minimalPrimes = {irrelevantIdeal k 5} := by
        ext q
        simp only [Ideal.minimalPrimes, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨hq_prime, hle⟩, _⟩
          have hirr_le_q : irrelevantIdeal k 5 ≤ q := by
            rw [← hrad]; exact hq_prime.radical_le_iff.mpr hle
          exact (hirr_max.eq_of_le hq_prime.ne_top hirr_le_q).symm
        · rintro rfl
          refine ⟨⟨hirr_max.isPrime, ?_⟩, fun q ⟨hq_prime, hle⟩ _ => ?_⟩
          · rw [← hrad]; exact Ideal.le_radical
          · rw [← hrad]; exact hq_prime.radical_le_iff.mpr hle
      rw [Ideal.height_eq_inf_minimalPrimes, hmin, iInf_singleton]
    rw [hht_eq, mvPolynomial_maximal_height k 5 (irrelevantIdeal k 5)]
    exact le_rfl
  have hpZ_ht : p_Z.height.toNat = 0 := by
    change (⊥ : Ideal (MvPolynomial (Fin 5) k)).height.toNat = 0
    rw [Ideal.height_bot]; rfl
  -- universalPolyP is homogeneous of degree 6 ≥ 1, so it lies in irrelevantIdeal K 5 ≠ ⊤
  have hP_hom : (universalPolyP 3 5 5 5 p_Z V b F).IsHomogeneous 6 := by
    have := universalPolyP_isHomogeneous 3 5 5 5 2 p_Z V b F hF_hom
    simpa using this
  have hspan_ne_top : Ideal.span {universalPolyP 3 5 5 5 p_Z V b F} ≠ ⊤ := by
    intro htop
    have hle : Ideal.span {universalPolyP 3 5 5 5 p_Z V b F} ≤ irrelevantIdeal K 5 := by
      rw [Ideal.span_singleton_le_iff_mem, mem_irrelevantIdeal_iff]
      by_contra h0
      have hdeg := hP_hom (by rwa [← MvPolynomial.constantCoeff_eq])
      simp at hdeg
    exact irrelevantIdeal_ne_top 5 (top_unique (htop ▸ hle))
  obtain ⟨P, hP_min, hP_ht_eq⟩ := exists_minimalPrime_height_eq _ hspan_ne_top
  have : P.IsPrime := hP_min.1.1
  have hP_mem : universalPolyP 3 5 5 5 p_Z V b F ∈ P :=
    hP_min.1.2 (Ideal.subset_span rfl)
  have hP_ht_le1 : P.height ≤ 1 := by
    rw [hP_ht_eq]
    simpa using Ideal.height_span_le_card_of_span_ne_top
      (s := ({universalPolyP 3 5 5 5 p_Z V b F} : Finset (MvPolynomial (Fin 5) K)))
      (by simpa using hspan_ne_top)
  have hP_ht_lt5 : P.height < ((5 - p_Z.height.toNat - 0 : ℕ) : ℕ∞) := by
    rw [hpZ_ht]
    exact lt_of_le_of_lt hP_ht_le1 (by decide)
  have hres := modp_chow_universal_length_dvd 3 5 5 5 0 5 2 (by decide) rfl p_Z V b F
    hF_hom hF_ht P hP_mem hP_ht_lt5
  rcases hres with ⟨hQ₂_prime, _, _, _, hmain⟩
  refine ⟨P, inferInstance, hP_mem, by simpa [hpZ_ht] using hP_ht_lt5, hQ₂_prime, ?_⟩
  intro _
  obtain ⟨hpow_not, _, hlen_ne_top, hdvd⟩ := hmain
  exact ⟨hpow_not 2 (by decide) (by decide), hlen_ne_top, hdvd⟩

/-- **Theorem 2.1 (`nilp:modp`), Full General-Ideal Part (a) and Local-Length Part (b):**
Over any perfect field `k` of prime characteristic `p` (without requiring `p ∤ d_0`), let
`F_0, …, F_{N-1} ∈ k[u_0,…,u_{h-1}]` be homogeneous forms of degree `d_0 ≥ 1` generating an ideal
of height `≥ r`, `p_Z ⊂ k[T_0,…,T_{N-1}]` a prime of height `c`, `K = Frac(k[T] / p_Z)`,
`V ⊆ K^h` a `K`-subspace of codimension `s` (`e + s = h`) with basis `b`.
Let `I ⊂ K[ξ_0,…,ξ_{e-1}]` be any homogeneous ideal with `universalPolyP ∈ I.radical`, and let
`P ∈ I.minimalPrimes` be any minimal prime of `I` of height `P.height < r - c - s`.
Set `φ = MvPolynomial.map (frobenius K p)` and `Q₂ = (P.map φ).radical`. Then:
1. `Q₂` is prime with `Q₂.comap φ = P`, `Q₂.height = P.height`, and `universalPolyQ ∈ Q₂`.
2. **(Part a — general ideal `I`):** For every `1 ≤ M ≤ p - 1`,
   `(universalPolyQ)^M ∉ (I.map φ) R_{0, Q₂}`.
3. **(Part b — local length):** In `A = Localization.AtPrime Q₂ ⧸ (P.map φ) R_{0, Q₂}`,
   `(p : ℕ∞) ≤ Module.length A A`, `Module.length A A ≠ ⊤`, and `p ∣ (Module.length A A).toNat`. -/
theorem nilp_modp_ideal_and_length {k : Type*} [Field k] [PerfectField k]
    (p N h e s r d₀ : ℕ) [Fact p.Prime] [CharP k p]
    (hd₀ : 1 ≤ d₀) (hes : e + s = h)
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k)
    (hF_hom : ∀ i, (F i).IsHomogeneous d₀)
    (hF_ht : (r : ℕ∞) ≤ (Ideal.span (Set.range F)).height)
    (I : Ideal (MvPolynomial (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))))
    (_hI_hom : IsHomogeneousIdeal I)
    (hI_rad : universalPolyP p N h e p_Z V b F ∈ I.radical)
    (P : Ideal (MvPolynomial (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))))
    (hP_min : P ∈ I.minimalPrimes)
    (hP_ht : P.height < ((r - p_Z.height.toNat - s : ℕ) : ℕ∞)) :
    let K := FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)
    letI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    let φ : MvPolynomial (Fin e) K →+* MvPolynomial (Fin e) K := MvPolynomial.map (frobenius K p)
    let Q₂ := (P.map φ).radical
    Q₂.IsPrime ∧ Q₂.comap φ = P ∧ Q₂.height = P.height ∧
      universalPolyQ p N h e p_Z V b F ∈ Q₂ ∧
      ∀ [Q₂.IsPrime],
        letI : CommRing (Localization.AtPrime Q₂) := inferInstance
        (∀ M : ℕ, 1 ≤ M → M ≤ p - 1 →
          algebraMap (MvPolynomial (Fin e) K) (Localization.AtPrime Q₂)
            ((universalPolyQ p N h e p_Z V b F) ^ M) ∉
              (I.map φ).map (algebraMap (MvPolynomial (Fin e) K) (Localization.AtPrime Q₂))) ∧
        let A := Localization.AtPrime Q₂ ⧸
          (P.map φ).map (algebraMap (MvPolynomial (Fin e) K) (Localization.AtPrime Q₂))
        (p : ℕ∞) ≤ Module.length A A ∧
          Module.length A A ≠ ⊤ ∧
          p ∣ (Module.length A A).toNat := by
  have hP_prime : P.IsPrime := hP_min.1.1
  have hIP : I ≤ P := hP_min.1.2
  have hP_mem : universalPolyP p N h e p_Z V b F ∈ P :=
    (hP_prime.radical_le_iff.mpr hIP) hI_rad
  have hres := modp_chow_universal_length_dvd p N h e s r d₀ hd₀ hes p_Z V b F
    hF_hom hF_ht P hP_mem hP_ht
  rcases hres with ⟨hQ₂_prime, hcomap, hht, hQmem, hmain⟩
  refine ⟨hQ₂_prime, hcomap, hht, hQmem, ?_⟩
  intro _
  obtain ⟨hpowP, hlen_ge, hlen_ne, hdvd⟩ := hmain
  refine ⟨fun M hM1 hMp hmemI => hpowP M hM1 hMp ?_, hlen_ge, hlen_ne, hdvd⟩
  exact Ideal.map_mono (Ideal.map_mono hIP) hmemI

/-- Concrete non-vacuous witness for `nilp_modp_ideal_and_length` with a non-prime homogeneous
ideal `I = ((P_y|_V)^2)` (`p = 3`, `N = h = e = r = 5`, `d_0 = 2`, `F_i = X_i^2`). -/
theorem nilp_modp_ideal_witness :
    let k := ZMod 3
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    let p_Z : Ideal (MvPolynomial (Fin 5) k) := ⊥
    let K := FractionRing (MvPolynomial (Fin 5) k ⧸ p_Z)
    haveI : CharP K 3 := charP_of_injective_algebraMap (algebraMap k K).injective 3
    let V : Submodule K (Fin 5 → K) := ⊤
    let b : Module.Basis (Fin 5) K V :=
      (Pi.basisFun K (Fin 5)).map (Submodule.topEquiv.symm)
    let F : Fin 5 → MvPolynomial (Fin 5) k := fun i => (MvPolynomial.X i) ^ 2
    let I : Ideal (MvPolynomial (Fin 5) K) :=
      Ideal.span {(universalPolyP 3 5 5 5 p_Z V b F) ^ 2}
    let φ : MvPolynomial (Fin 5) K →+* MvPolynomial (Fin 5) K := MvPolynomial.map (frobenius K 3)
    ∃ (P : Ideal (MvPolynomial (Fin 5) K)),
      P ∈ I.minimalPrimes ∧
      P.height < 5 ∧
      let Q₂ := (P.map φ).radical
      Q₂.IsPrime ∧
      ∀ [Q₂.IsPrime],
        algebraMap (MvPolynomial (Fin 5) K) (Localization.AtPrime Q₂)
          ((universalPolyQ 3 5 5 5 p_Z V b F) ^ 2) ∉
            (I.map φ).map (algebraMap (MvPolynomial (Fin 5) K) (Localization.AtPrime Q₂)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let k := ZMod 3
  let p_Z : Ideal (MvPolynomial (Fin 5) k) := ⊥
  let K := FractionRing (MvPolynomial (Fin 5) k ⧸ p_Z)
  have : CharP K 3 := charP_of_injective_algebraMap (algebraMap k K).injective 3
  let V : Submodule K (Fin 5 → K) := ⊤
  let b : Module.Basis (Fin 5) K V :=
    (Pi.basisFun K (Fin 5)).map (Submodule.topEquiv.symm)
  let F : Fin 5 → MvPolynomial (Fin 5) k := fun i => (MvPolynomial.X i) ^ 2
  have hF_hom : ∀ i : Fin 5, (F i).IsHomogeneous 2 := fun i => by
    simpa [F] using (MvPolynomial.isHomogeneous_X k i).pow 2
  have hirr_max : (irrelevantIdeal k 5).IsMaximal := by
    have hker : RingHom.ker (MvPolynomial.constantCoeff (R := k) (σ := Fin 5)) = irrelevantIdeal k 5 := by
      ext f; exact (mem_irrelevantIdeal_iff f).symm
    rw [← hker]
    exact RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨MvPolynomial.C c, by simp⟩)
  have hF_ht : ((5 : ℕ) : ℕ∞) ≤ (Ideal.span (Set.range F)).height := by
    have hrad : (Ideal.span (Set.range F)).radical = irrelevantIdeal k 5 := by
      apply le_antisymm
      · refine hirr_max.isPrime.radical_le_iff.mpr ?_
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      · rw [irrelevantIdeal, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨2, Ideal.subset_span ⟨i, rfl⟩⟩
    have hht_eq : (Ideal.span (Set.range F)).height = (irrelevantIdeal k 5).height := by
      have hmin : (Ideal.span (Set.range F)).minimalPrimes = {irrelevantIdeal k 5} := by
        ext q
        simp only [Ideal.minimalPrimes, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨hq_prime, hle⟩, _⟩
          have hirr_le_q : irrelevantIdeal k 5 ≤ q := by
            rw [← hrad]; exact hq_prime.radical_le_iff.mpr hle
          exact (hirr_max.eq_of_le hq_prime.ne_top hirr_le_q).symm
        · rintro rfl
          refine ⟨⟨hirr_max.isPrime, ?_⟩, fun q ⟨hq_prime, hle⟩ _ => ?_⟩
          · rw [← hrad]; exact Ideal.le_radical
          · rw [← hrad]; exact hq_prime.radical_le_iff.mpr hle
      rw [Ideal.height_eq_inf_minimalPrimes, hmin, iInf_singleton]
    rw [hht_eq, mvPolynomial_maximal_height k 5 (irrelevantIdeal k 5)]
  have hpZ_ht : p_Z.height.toNat = 0 := by
    change (⊥ : Ideal (MvPolynomial (Fin 5) k)).height.toNat = 0
    rw [Ideal.height_bot]; rfl
  let Ppoly := universalPolyP 3 5 5 5 p_Z V b F
  let I : Ideal (MvPolynomial (Fin 5) K) := Ideal.span {Ppoly ^ 2}
  have hP_hom : Ppoly.IsHomogeneous 6 := by
    have := universalPolyP_isHomogeneous 3 5 5 5 2 p_Z V b F hF_hom
    simpa [Ppoly] using this
  have hI_hom : IsHomogeneousIdeal I := by
    have hweight_deg : ∀ u : Fin 5 →₀ ℕ, Finsupp.weight (1 : Fin 5 → ℕ) u = u.degree := fun u => by
      simp only [Finsupp.weight_apply, Finsupp.degree, Finsupp.sum]
      refine Finset.sum_congr rfl fun i _ => by simp
    have hdeg_add : ∀ u v : Fin 5 →₀ ℕ, (u + v).degree = u.degree + v.degree := fun u v => by
      rw [← hweight_deg, ← hweight_deg, ← hweight_deg, map_add]
    intro f hf n
    rw [Ideal.mem_span_singleton] at hf ⊢
    rcases hf with ⟨g, rfl⟩
    have hP2 : (Ppoly ^ 2).IsHomogeneous 12 := by simpa using hP_hom.pow 2
    by_cases hn : 12 ≤ n
    · refine ⟨MvPolynomial.homogeneousComponent (n - 12) g, ?_⟩
      ext d
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hd : d.degree = n
      · rw [if_pos hd, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
        refine Finset.sum_congr rfl fun xy hxy => ?_
        rw [Finset.mem_antidiagonal] at hxy
        by_cases h1 : xy.1.degree = 12
        · have h2 : xy.2.degree = n - 12 := by
            have := congrArg Finsupp.degree hxy
            rw [hdeg_add] at this
            omega
          rw [MvPolynomial.coeff_homogeneousComponent, if_pos h2]
        · have hzero : (Ppoly ^ 2).coeff xy.1 = 0 := by
            by_contra hne
            exact h1 ((hweight_deg xy.1).symm.trans (hP2 hne))
          simp [hzero]
      · rw [if_neg hd]
        symm
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun xy hxy => ?_
        rw [Finset.mem_antidiagonal] at hxy
        by_cases h1 : xy.1.degree = 12
        · have h2 : xy.2.degree ≠ n - 12 := by
            intro heq
            apply hd
            have := congrArg Finsupp.degree hxy
            rw [hdeg_add] at this
            omega
          rw [MvPolynomial.coeff_homogeneousComponent, if_neg h2, mul_zero]
        · have hzero : (Ppoly ^ 2).coeff xy.1 = 0 := by
            by_contra hne
            exact h1 ((hweight_deg xy.1).symm.trans (hP2 hne))
          simp [hzero]
    · refine ⟨0, ?_⟩
      rw [mul_zero]
      ext d
      rw [MvPolynomial.coeff_homogeneousComponent]
      change (if d.degree = n then (Ppoly ^ 2 * g).coeff d else 0) = 0
      split_ifs with hd
      · rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun xy hxy => ?_
        rw [Finset.mem_antidiagonal] at hxy
        by_cases h1 : xy.1.degree = 12
        · have := congrArg Finsupp.degree hxy
          rw [hdeg_add] at this
          omega
        · have hzero : (Ppoly ^ 2).coeff xy.1 = 0 := by
            by_contra hne
            exact h1 ((hweight_deg xy.1).symm.trans (hP2 hne))
          simp [hzero]
      · rfl
  have hI_rad : Ppoly ∈ I.radical := ⟨2, Ideal.subset_span rfl⟩
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have hle : I ≤ irrelevantIdeal K 5 := by
      rw [Ideal.span_singleton_le_iff_mem, mem_irrelevantIdeal_iff]
      by_contra h0
      have hdeg := (hP_hom.pow 2) (by rwa [← MvPolynomial.constantCoeff_eq])
      simp at hdeg
    exact irrelevantIdeal_ne_top 5 (top_unique (htop ▸ hle))
  obtain ⟨P, hP_min, hP_ht_eq⟩ := exists_minimalPrime_height_eq I hI_ne_top
  have hP_ht_le1 : P.height ≤ 1 := by
    rw [hP_ht_eq]
    simpa [I] using Ideal.height_span_le_card_of_span_ne_top
      (s := ({Ppoly ^ 2} : Finset (MvPolynomial (Fin 5) K)))
      (by simpa [I] using hI_ne_top)
  have hP_ht_lt5 : P.height < ((5 - p_Z.height.toNat - 0 : ℕ) : ℕ∞) := by
    rw [hpZ_ht]
    exact lt_of_le_of_lt hP_ht_le1 (by decide)
  have hres := nilp_modp_ideal_and_length 3 5 5 5 0 5 2 (by decide) rfl p_Z V b F
    hF_hom hF_ht I hI_hom hI_rad P hP_min hP_ht_lt5
  rcases hres with ⟨hQ₂_prime, _, _, _, hmain⟩
  refine ⟨P, hP_min, by simpa [hpZ_ht] using hP_ht_lt5, hQ₂_prime, ?_⟩
  intro _
  exact (hmain).1 2 (by decide) (by decide)

end ConcreteWitness

end ChernPoly
