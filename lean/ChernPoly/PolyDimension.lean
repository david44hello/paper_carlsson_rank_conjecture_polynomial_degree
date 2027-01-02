-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ChernPoly.Defs
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.SeparablyGenerated
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section

open MvPolynomial Ideal

namespace ChernPoly

/-! # Polynomial Ring Dimension, Catenarity, Homogeneous Heights, and Derivations

Shared commutative-algebra toolkit for the accompanying paper:
1. `ringKrullDim (MvPolynomial (Fin n) k) = n` and maximal ideals have height `n`.
2. Catenarity / dimension formula `p.height + ringKrullDim (k[X_1,…,X_n] ⧸ p) = n`.
3. Homogeneous minimal primes and height bounds under adding generators or linear slices.
4. Transcendence degree of affine domain function fields equals Krull dimension `N - ht(p)`.
5. Lifting derivations to localizations and finite separable field extensions, and full-rank
   Jacobian derivations on function fields of varieties over perfect fields.
-/

section KrullDimAndCatenarity

/-- `ringKrullDim` of `MvPolynomial (Fin n) k` over a field `k` equals `n`. -/
lemma mvPolynomial_ringKrullDim (k : Type*) [Field k] (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) k) = (n : WithBot ℕ∞) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_isField
    (Field.toIsField k), zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Helper: lifting an `LTSeries` in `PrimeSpectrum R` along an injective integral map `R →+* S`. -/
private lemma exists_ltSeries_of_isIntegral_injective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [FaithfulSMul R S] [Algebra.IsIntegral R S] :
    ∀ (n : ℕ) (s : LTSeries (PrimeSpectrum R)), s.length = n →
      ∃ t : LTSeries (PrimeSpectrum S),
        t.length = n ∧ t.last.asIdeal.under R = s.last.asIdeal
  | 0, s, hlen => by
    have hbot : (⊥ : Ideal S).under R ≤ s.last.asIdeal := by
      intro x hx
      have hx0 : algebraMap R S x = 0 := Ideal.mem_bot.mp hx
      have : x = 0 := FaithfulSMul.algebraMap_injective R S (by simpa using hx0)
      rw [this]
      exact s.last.asIdeal.zero_mem
    obtain ⟨Q, _, hQ_prime, hQ_under⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral (S := S) s.last.asIdeal (⊥ : Ideal S) hbot
    refine ⟨RelSeries.singleton _ ⟨Q, hQ_prime⟩, rfl, ?_⟩
    rw [RelSeries.last_singleton]
    exact hQ_under
  | n + 1, s, hlen => by
    let s' := s.eraseLast
    have hs'len : s'.length = n := by simp [s', hlen]
    obtain ⟨t', ht'len, ht'over⟩ := exists_ltSeries_of_isIntegral_injective (R := R) (S := S) n s' hs'len
    have hlt : s'.last.asIdeal < s.last.asIdeal := by
      have hstep := s.step ⟨n, by omega⟩
      have h1 : s'.last = s (Fin.castSucc ⟨n, by omega⟩) := by
        simp [RelSeries.last, s', RelSeries.eraseLast, hlen]
      have h2 : s.last = s (Fin.succ ⟨n, by omega⟩) := by
        simp only [RelSeries.last]
        congr 1; ext; simp [hlen]
      rw [h1, h2]
      exact hstep
    obtain ⟨Q, hleQ, hQ_prime, hQ_under⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime (S := S)
        s.last.asIdeal t'.last.asIdeal (ht'over.symm ▸ hlt.le)
    have hltQ : t'.last.asIdeal < Q := by
      refine lt_of_le_of_ne hleQ fun heq => hlt.ne ?_
      rw [← ht'over, ← hQ_under, heq]
    refine ⟨t'.snoc ⟨Q, hQ_prime⟩ hltQ, by simp [ht'len], ?_⟩
    rw [RelSeries.last_snoc]
    exact hQ_under

/-- Injective integral ring homomorphisms preserve `ringKrullDim`. -/
lemma ringKrullDim_eq_of_isIntegral_injective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hinj : Function.Injective f) (hint : f.IsIntegral) :
    ringKrullDim R = ringKrullDim S := by
  by_cases hR : Subsingleton R
  · have : Subsingleton S := by
      refine ⟨fun a b => ?_⟩
      have h0 : (1 : S) = 0 := by
        rw [← map_one f, ← map_zero f, Subsingleton.elim (1 : R) 0]
      calc a = a * 1 := (mul_one a).symm
        _ = a * 0 := by rw [h0]
        _ = 0 := mul_zero a
        _ = b * 0 := (mul_zero b).symm
        _ = b * 1 := by rw [h0]
        _ = b := mul_one b
    rw [ringKrullDim_eq_bot_of_subsingleton, ringKrullDim_eq_bot_of_subsingleton]
  · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
    have : Nontrivial S := hinj.nontrivial
    have : Nonempty (PrimeSpectrum R) := PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
    have : Nonempty (PrimeSpectrum S) := PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
    algebraize [f]
    have : Algebra.IsIntegral R S := ⟨hint⟩
    have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
    have hle1 : ringKrullDim R ≤ ringKrullDim S := by
      rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length,
        WithBot.coe_le_coe]
      refine iSup_le fun s => ?_
      obtain ⟨t, htlen, _⟩ := exists_ltSeries_of_isIntegral_injective (R := R) (S := S) s.length s rfl
      exact le_trans (by simp [htlen])
        (le_iSup (fun t : LTSeries (PrimeSpectrum S) => (t.length : ℕ∞)) t)
    have hle2 : ringKrullDim S ≤ ringKrullDim R := by
      rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length,
        WithBot.coe_le_coe]
      refine iSup_le fun t => ?_
      let s : LTSeries (PrimeSpectrum R) :=
        { length := t.length
          toFun := fun i => ⟨(t i).asIdeal.comap (algebraMap R S), inferInstance⟩
          step := fun i => by
            have hlt : (t i.castSucc).asIdeal < (t i.succ).asIdeal := t.step i
            exact Ideal.IsIntegral.under_lt_under hlt }
      exact le_trans (by simp [s])
        (le_iSup (fun s : LTSeries (PrimeSpectrum R) => (s.length : ℕ∞)) s)
    exact le_antisymm hle1 hle2

/-- Every maximal ideal of `MvPolynomial (Fin n) k` over a field `k` has height `n`. -/
lemma mvPolynomial_maximal_height (k : Type*) [Field k] :
    ∀ (n : ℕ) (M : Ideal (MvPolynomial (Fin n) k)) [M.IsMaximal], M.height = (n : ℕ∞)
  | 0, M, hM => by
    have hfield : IsField (MvPolynomial (Fin 0) k) :=
      (MvPolynomial.isEmptyRingEquiv k (Fin 0)).toMulEquiv.isField (Field.toIsField k)
    let _ : Field (MvPolynomial (Fin 0) k) := hfield.toField
    have hbot : M = ⊥ := (Ideal.eq_bot_or_top M).resolve_right hM.ne_top
    rw [hbot, Ideal.height_bot]
    rfl
  | n + 1, M, hM => by
    let eFin : MvPolynomial (Fin (n + 1)) k ≃+* Polynomial (MvPolynomial (Fin n) k) :=
      (MvPolynomial.renameEquiv k (finSuccEquiv n)).toRingEquiv.trans
        (MvPolynomial.optionEquivLeft k (Fin n)).toRingEquiv
    let P : Ideal (Polynomial (MvPolynomial (Fin n) k)) := M.map eFin
    have hP : P.IsMaximal := Ideal.map_isMaximal_of_equiv eFin
    have hM_eq : M.height = P.height := (eFin.height_map M).symm
    let p : Ideal (MvPolynomial (Fin n) k) := P.comap Polynomial.C
    have hp_max : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing P
    have hOver : P.LiesOver p := ⟨rfl⟩
    have hne : P ≠ p.map Polynomial.C := by
      intro heq
      let _ : Field (Polynomial (MvPolynomial (Fin n) k) ⧸ P) := Ideal.Quotient.field P
      have hfield : IsField (Polynomial (MvPolynomial (Fin n) k) ⧸ P) := Field.toIsField _
      have hnot : ¬ IsField (Polynomial (MvPolynomial (Fin n) k ⧸ p)) :=
        Polynomial.not_isField (MvPolynomial (Fin n) k ⧸ p)
      let φ : Polynomial (MvPolynomial (Fin n) k) →+* Polynomial (MvPolynomial (Fin n) k ⧸ p) :=
        Polynomial.mapRingHom (Ideal.Quotient.mk p)
      have hφ_surj : Function.Surjective φ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective
      have hφ_ker : RingHom.ker φ = P := by
        rw [heq]
        ext f
        simp only [RingHom.mem_ker, φ, Polynomial.coe_mapRingHom]
        rw [Ideal.mem_map_C_iff]
        constructor
        · intro h0 m
          have hm := congrArg (fun g : Polynomial (MvPolynomial (Fin n) k ⧸ p) => g.coeff m) h0
          simpa [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] using hm
        · intro hcoeff
          ext m
          simpa [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] using hcoeff m
      let eqv := (Ideal.quotEquivOfEq hφ_ker.symm).trans
        (RingHom.quotientKerEquivOfSurjective hφ_surj)
      exact hnot (eqv.symm.toMulEquiv.isField hfield)
    have hgt : p.map Polynomial.C < P := lt_of_le_of_ne Ideal.map_comap_le hne.symm
    have hP_ht : P.height = p.height + 1 := Polynomial.height_eq_height_add_one p P
    have hp_ht : p.height = (n : ℕ∞) := mvPolynomial_maximal_height k n p
    rw [hM_eq, hP_ht, hp_ht]
    norm_cast

/-- For any ring `R` and prime ideal `p`, `ringKrullDim (R ⧸ p)` equals the coheight of `p` in
`PrimeSpectrum R`. -/
lemma ringKrullDim_quotient_eq_coheight {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime] :
    ringKrullDim (R ⧸ p) = (Order.coheight (⟨p, ‹_›⟩ : PrimeSpectrum R) : WithBot ℕ∞) := by
  rw [ringKrullDim, Order.coheight_eq_krullDim_Ici]
  let e : PrimeSpectrum (R ⧸ p) ≃o Set.Ici (⟨p, ‹_›⟩ : PrimeSpectrum R) :=
    { toFun := fun q => ⟨PrimeSpectrum.comap (Ideal.Quotient.mk p) q, by
        intro x hx
        change Ideal.Quotient.mk p x ∈ q.asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact q.asIdeal.zero_mem⟩
      invFun := fun q => ⟨q.1.asIdeal.map (Ideal.Quotient.mk p),
        Ideal.isPrime_map_quotientMk_of_isPrime q.2⟩
      left_inv := fun q => by
        ext1
        exact Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _
      right_inv := fun q => by
        ext1; ext1
        rw [PrimeSpectrum.comap_asIdeal, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
        have hker : RingHom.ker (Ideal.Quotient.mk p) = p := Ideal.mk_ker
        change q.1.asIdeal ⊔ RingHom.ker (Ideal.Quotient.mk p) = q.1.asIdeal
        rw [hker, sup_eq_left.mpr q.2]
      map_rel_iff' := fun {a b} => by
        change a.asIdeal.comap (Ideal.Quotient.mk p) ≤ b.asIdeal.comap (Ideal.Quotient.mk p) ↔
          a.asIdeal ≤ b.asIdeal
        exact Ideal.comap_le_comap_iff_of_surjective _ Ideal.Quotient.mk_surjective _ _ }
  exact Order.krullDim_eq_of_orderIso e

/-- For any ring `R` and prime ideal `p`, `p.height + ringKrullDim (R ⧸ p) ≤ ringKrullDim R`. -/
lemma ideal_height_add_ringKrullDim_quotient_le {R : Type*} [CommRing R] (p : Ideal R)
    [p.IsPrime] :
    (p.height : WithBot ℕ∞) + ringKrullDim (R ⧸ p) ≤ ringKrullDim R := by
  have : Nonempty (PrimeSpectrum R) := ⟨⟨p, ‹_›⟩⟩
  rw [ringKrullDim_quotient_eq_coheight p, ringKrullDim,
    Order.krullDim_eq_iSup_height_add_coheight_of_nonempty,
    ← WithBot.coe_add, WithBot.coe_le_coe]
  rw [PrimeSpectrum.height_eq_orderHeight ⟨p, ‹_›⟩]
  exact le_iSup (fun a : PrimeSpectrum R => Order.height a + Order.coheight a) ⟨p, ‹_›⟩

/-- Under an algebra map with `HasGoingDown`, height of a prime is at least the height of its
contraction. -/
lemma height_under_le_of_hasGoingDown {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.HasGoingDown R S] (P : Ideal S) [P.IsPrime] :
    (P.under R).height ≤ P.height := by
  rw [PrimeSpectrum.height_eq_orderHeight ⟨P.under R, inferInstance⟩,
    PrimeSpectrum.height_eq_orderHeight ⟨P, ‹_›⟩,
    Order.height_eq_iSup_last_eq, Order.height_eq_iSup_last_eq]
  refine iSup_le fun s => iSup_le fun hs => ?_
  have : P.LiesOver s.last.asIdeal := ⟨congrArg PrimeSpectrum.asIdeal hs⟩
  obtain ⟨t, htlen, htlast, _⟩ := Ideal.exists_ltSeries_of_hasGoingDown s P
  exact le_trans (by simp [htlen])
    (le_iSup₂ (f := fun (t : LTSeries (PrimeSpectrum S)) (_ : t.last = ⟨P, ‹_›⟩) => (t.length : ℕ∞))
      t htlast)

/-- For a prime `p₁ ≤ p` with `p₁ ≠ ⊥` in an integral domain, `(p.map (mk p₁)).height + 1 ≤ p.height`. -/
lemma height_map_quotient_add_one_le {R : Type*} [CommRing R] [IsDomain R]
    {p₁ p : Ideal R} [p₁.IsPrime] [p.IsPrime] (hp₁ : p₁ ≠ ⊥) (hle : p₁ ≤ p) :
    (p.map (Ideal.Quotient.mk p₁)).height + 1 ≤ p.height := by
  have hPrime : (p.map (Ideal.Quotient.mk p₁)).IsPrime :=
    Ideal.isPrime_map_quotientMk_of_isPrime hle
  rw [PrimeSpectrum.height_eq_orderHeight ⟨p.map (Ideal.Quotient.mk p₁), hPrime⟩,
    PrimeSpectrum.height_eq_orderHeight ⟨p, ‹_›⟩,
    Order.height_eq_iSup_last_eq, Order.height_eq_iSup_last_eq]
  have hne : Nonempty { s : LTSeries (PrimeSpectrum (R ⧸ p₁)) //
      s.last = ⟨p.map (Ideal.Quotient.mk p₁), hPrime⟩ } :=
    ⟨⟨RelSeries.singleton _ ⟨p.map (Ideal.Quotient.mk p₁), hPrime⟩, RelSeries.last_singleton _⟩⟩
  rw [iSup_subtype', ENat.iSup_add]
  refine iSup_le fun ⟨s, hs⟩ => ?_
  let sLift : LTSeries (PrimeSpectrum R) :=
    { length := s.length
      toFun := fun i => ⟨(s i).asIdeal.comap (Ideal.Quotient.mk p₁), inferInstance⟩
      step := fun i => by
        have hlt : (s i.castSucc).asIdeal < (s i.succ).asIdeal := s.step i
        refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq => hlt.ne ?_
        have hmap := congrArg (Ideal.map (Ideal.Quotient.mk p₁)) heq
        rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
          Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hmap }
  have hhead : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) < sLift.head := by
    change (⊥ : Ideal R) < (s.head).asIdeal.comap (Ideal.Quotient.mk p₁)
    refine lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hp₁) ?_
    intro x hx
    change Ideal.Quotient.mk p₁ x ∈ (s.head).asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact (s.head).asIdeal.zero_mem
  let t := sLift.cons ⟨⊥, Ideal.isPrime_bot⟩ hhead
  have htlast : t.last = ⟨p, ‹_›⟩ := by
    ext1
    rw [RelSeries.last_cons]
    change (s.last).asIdeal.comap (Ideal.Quotient.mk p₁) = p
    rw [congrArg PrimeSpectrum.asIdeal hs,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    have hker : RingHom.ker (Ideal.Quotient.mk p₁) = p₁ := Ideal.mk_ker
    change p ⊔ RingHom.ker (Ideal.Quotient.mk p₁) = p
    rw [hker, sup_eq_left.mpr hle]
  exact le_trans (by simp [t, sLift])
    (le_iSup₂ (f := fun (t : LTSeries (PrimeSpectrum R)) (_ : t.last = ⟨p, ‹_›⟩) => (t.length : ℕ∞))
      t htlast)

/-- **Dimension formula for polynomial rings over a field:**
For any field `k`, `n : ℕ`, and prime ideal `p : Ideal (MvPolynomial (Fin n) k)`,
`p.height + ringKrullDim (k[X_1,…,X_n] ⧸ p) = n`. -/
theorem mvPolynomial_prime_height_add_ringKrullDim_quotient (k : Type*) [Field k] :
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) k)) [p.IsPrime],
      (p.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin n) k ⧸ p) = (n : WithBot ℕ∞)
  | 0, p, hp => by
    have hfield : IsField (MvPolynomial (Fin 0) k) :=
      (MvPolynomial.isEmptyRingEquiv k (Fin 0)).toMulEquiv.isField (Field.toIsField k)
    let _ : Field (MvPolynomial (Fin 0) k) := hfield.toField
    have hbot : p = ⊥ := (Ideal.eq_bot_or_top p).resolve_right hp.ne_top
    subst hbot
    rw [Ideal.height_bot, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      mvPolynomial_ringKrullDim]
    simp
  | n + 1, p, hp => by
    refine le_antisymm ?_ ?_
    · rw [← mvPolynomial_ringKrullDim k (n + 1)]
      exact ideal_height_add_ringKrullDim_quotient_le p
    · by_cases hbot : p = ⊥
      · subst hbot
        rw [Ideal.height_bot, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
          mvPolynomial_ringKrullDim]
        simp
      · obtain ⟨f, hf_mem, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        have hex : ∃ g : MvPolynomial (Fin (n + 1)) k, Prime g ∧ g ∈ p := by
          obtain ⟨fs, hfs_irr, hfs_ass⟩ := UniqueFactorizationMonoid.exists_prime_factors f hf_ne
          have hprod_mem : fs.prod ∈ p := by
            obtain ⟨u, hu⟩ := hfs_ass
            have : fs.prod = f * (↑u⁻¹ : MvPolynomial (Fin (n + 1)) k) := by
              rw [← hu, mul_assoc, Units.mul_inv, mul_one]
            rw [this]
            exact p.mul_mem_right _ hf_mem
          obtain ⟨g, hg_mem_fs, hg_mem_p⟩ := (hp.multiset_prod_mem_iff_exists_mem fs).mp hprod_mem
          exact ⟨g, hfs_irr g hg_mem_fs, hg_mem_p⟩
        obtain ⟨g, hg_prime, hg_mem⟩ := hex
        let p₁ : Ideal (MvPolynomial (Fin (n + 1)) k) := Ideal.span {g}
        have hp₁_prime : p₁.IsPrime := (Ideal.span_singleton_prime hg_prime.ne_zero).mpr hg_prime
        have hp₁_ne : p₁ ≠ ⊥ := by
          intro h
          have : g ∈ (⊥ : Ideal _) := h ▸ Ideal.subset_span (Set.mem_singleton g)
          exact hg_prime.ne_zero (Ideal.mem_bot.mp this)
        have hp₁_le : p₁ ≤ p := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hg_mem)
        obtain ⟨M, hM_max, hp₁_le_M⟩ := Ideal.exists_le_maximal p₁ hp₁_prime.ne_top
        have hdim_p₁ : ringKrullDim (MvPolynomial (Fin (n + 1)) k ⧸ p₁) + 1 =
            ((n + 1 : ℕ) : WithBot ℕ∞) := by
          rw [← mvPolynomial_ringKrullDim k (n + 1)]
          exact Module.ringKrullDim_quotient_add_one_of_mem_nonZeroDivisors
            (mem_nonZeroDivisors_of_ne_zero hg_prime.ne_zero)
            (by rw [mvPolynomial_maximal_height k (n + 1) M, mvPolynomial_ringKrullDim]; rfl)
            (hp₁_le_M (Ideal.subset_span (Set.mem_singleton g)))
        have hdim_p₁_eq : ringKrullDim (MvPolynomial (Fin (n + 1)) k ⧸ p₁) = (n : WithBot ℕ∞) := by
          cases h : ringKrullDim (MvPolynomial (Fin (n + 1)) k ⧸ p₁) with
          | bot =>
            exfalso
            have hnt : Nontrivial (MvPolynomial (Fin (n + 1)) k ⧸ p₁) :=
              Ideal.Quotient.nontrivial_iff.mpr hp₁_prime.ne_top
            exact (ringKrullDim_eq_bot_iff_subsingleton.not.mpr
              (not_subsingleton_iff_nontrivial.mpr hnt)) h
          | coe a =>
            rw [h] at hdim_p₁
            have ha : a + 1 = (n + 1 : ℕ∞) := by
              have := WithBot.coe_inj.mp hdim_p₁
              simpa using this
            have ha' : a = (n : ℕ∞) := by
              cases a with
              | top =>
                exfalso
                simp only [top_add] at ha
                exact ENat.top_ne_natCast (n + 1) ha
              | coe m =>
                norm_cast at ha
                exact congrArg Nat.cast (Nat.succ.inj ha)
            simp [ha']
        obtain ⟨s, _, φ, hφ_inj, hφ_int⟩ :=
          exists_integral_inj_algHom_of_quotient p₁ hp₁_prime.ne_top
        have hs_eq_n : s = n := by
          have hdim_s := ringKrullDim_eq_of_isIntegral_injective φ.toRingHom hφ_inj hφ_int
          rw [mvPolynomial_ringKrullDim, hdim_p₁_eq] at hdim_s
          have := WithBot.coe_inj.mp hdim_s
          exact Nat.cast_injective this
        subst hs_eq_n
        algebraize [φ.toRingHom]
        have : FaithfulSMul (MvPolynomial (Fin s) k) (MvPolynomial (Fin (s + 1)) k ⧸ p₁) :=
          (faithfulSMul_iff_algebraMap_injective _ _).mpr hφ_inj
        have : Algebra.IsIntegral (MvPolynomial (Fin s) k) (MvPolynomial (Fin (s + 1)) k ⧸ p₁) :=
          ⟨hφ_int⟩
        have : IsDomain (MvPolynomial (Fin (s + 1)) k ⧸ p₁) := Ideal.Quotient.isDomain p₁
        have : Algebra.HasGoingDown (MvPolynomial (Fin s) k) (MvPolynomial (Fin (s + 1)) k ⧸ p₁) :=
          inferInstance
        let p' : Ideal (MvPolynomial (Fin (s + 1)) k ⧸ p₁) := p.map (Ideal.Quotient.mk p₁)
        have hp'_prime : p'.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hp₁_le
        let q₀ : Ideal (MvPolynomial (Fin s) k) := p'.under (MvPolynomial (Fin s) k)
        have hq₀_prime : q₀.IsPrime := inferInstance
        have hht_le : q₀.height ≤ p'.height := height_under_le_of_hasGoingDown p'
        let ψ : (MvPolynomial (Fin s) k) ⧸ q₀ →+* (MvPolynomial (Fin (s + 1)) k ⧸ p₁) ⧸ p' :=
          Ideal.quotientMap p' (algebraMap (MvPolynomial (Fin s) k) (MvPolynomial (Fin (s + 1)) k ⧸ p₁)) le_rfl
        have hψ_inj : Function.Injective ψ := by
          rw [injective_iff_map_eq_zero]
          intro x hx
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk p' (algebraMap _ _ b) = 0 at hx
          rw [Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
          exact hx
        have hψ_int : RingHom.IsIntegral ψ := by
          intro y
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
          obtain ⟨q, hq_monic, hq_eval⟩ := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin s) k) a
          refine ⟨q.map (Ideal.Quotient.mk q₀), hq_monic.map _, ?_⟩
          rw [Polynomial.eval₂_map]
          have hcomm : ψ.comp (Ideal.Quotient.mk q₀) =
              (Ideal.Quotient.mk p').comp (algebraMap (MvPolynomial (Fin s) k) _) := by
            ext b <;> rfl
          rw [hcomm, ← Polynomial.hom_eval₂, hq_eval, map_zero]
        have hdim_quot : ringKrullDim ((MvPolynomial (Fin s) k) ⧸ q₀) =
            ringKrullDim (MvPolynomial (Fin (s + 1)) k ⧸ p) :=
          (ringKrullDim_eq_of_isIntegral_injective
            (R := (MvPolynomial (Fin s) k) ⧸ q₀)
            (S := (MvPolynomial (Fin (s + 1)) k ⧸ p₁) ⧸ p') ψ hψ_inj hψ_int).trans
            (ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hp₁_le))
        have ih := mvPolynomial_prime_height_add_ringKrullDim_quotient k s q₀
        have hht_p : p'.height + 1 ≤ p.height := height_map_quotient_add_one_le hp₁_ne hp₁_le
        have h1 : ((q₀.height + 1 : ℕ∞) : WithBot ℕ∞) ≤ (p.height : WithBot ℕ∞) := by
          rw [WithBot.coe_le_coe]
          exact le_trans (add_le_add_left hht_le 1) hht_p
        calc ((s + 1 : ℕ) : WithBot ℕ∞)
            = (s : WithBot ℕ∞) + 1 := by norm_cast
          _ = ((q₀.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin s) k ⧸ q₀)) + 1 := by
              rw [ih]
          _ = ((q₀.height + 1 : ℕ∞) : WithBot ℕ∞) +
                ringKrullDim (MvPolynomial (Fin s) k ⧸ q₀) := by
              rw [WithBot.coe_add, add_right_comm]; rfl
          _ ≤ (p.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin (s + 1)) k ⧸ p) := by
              rw [hdim_quot]
              exact add_le_add_left h1 _

/-- **Catenarity of polynomial rings over a field:**
For primes `p ≤ q` in `MvPolynomial (Fin n) k`, `q.height = p.height + (q.map (mk p)).height`. -/
theorem mvPolynomial_prime_height_add_height_quotient (k : Type*) [Field k] (n : ℕ)
    (p q : Ideal (MvPolynomial (Fin n) k)) [p.IsPrime] [q.IsPrime] (hle : p ≤ q) :
    q.height = p.height + (q.map (Ideal.Quotient.mk p)).height := by
  let q' : Ideal (MvPolynomial (Fin n) k ⧸ p) := q.map (Ideal.Quotient.mk p)
  have hq'_prime : q'.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hle
  obtain ⟨s, _, φ, hφ_inj, hφ_int⟩ :=
    exists_integral_inj_algHom_of_quotient p (Ideal.IsPrime.ne_top ‹_›)
  algebraize [φ.toRingHom]
  have : FaithfulSMul (MvPolynomial (Fin s) k) (MvPolynomial (Fin n) k ⧸ p) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hφ_inj
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) (MvPolynomial (Fin n) k ⧸ p) := ⟨hφ_int⟩
  have : IsDomain (MvPolynomial (Fin n) k ⧸ p) := Ideal.Quotient.isDomain p
  have : Algebra.HasGoingDown (MvPolynomial (Fin s) k) (MvPolynomial (Fin n) k ⧸ p) := inferInstance
  let q₀ : Ideal (MvPolynomial (Fin s) k) := q'.under (MvPolynomial (Fin s) k)
  have hq₀_prime : q₀.IsPrime := inferInstance
  have hdim_A : ringKrullDim (MvPolynomial (Fin n) k ⧸ p) = (s : WithBot ℕ∞) := by
    rw [← ringKrullDim_eq_of_isIntegral_injective φ.toRingHom hφ_inj hφ_int,
      mvPolynomial_ringKrullDim]
  let ψ : (MvPolynomial (Fin s) k) ⧸ q₀ →+* (MvPolynomial (Fin n) k ⧸ p) ⧸ q' :=
    Ideal.quotientMap q' (algebraMap (MvPolynomial (Fin s) k) (MvPolynomial (Fin n) k ⧸ p)) le_rfl
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk q' (algebraMap _ _ b) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
    exact hx
  have hψ_int : RingHom.IsIntegral ψ := fun y => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨f, hf_monic, hf_eval⟩ := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin s) k) a
    refine ⟨f.map (Ideal.Quotient.mk q₀), hf_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomm : ψ.comp (Ideal.Quotient.mk q₀) =
        (Ideal.Quotient.mk q').comp (algebraMap (MvPolynomial (Fin s) k) _) := by
      ext b <;> rfl
    rw [hcomm, ← Polynomial.hom_eval₂, hf_eval, map_zero]
  have hdim_q' : ringKrullDim (MvPolynomial (Fin s) k ⧸ q₀) =
      ringKrullDim (MvPolynomial (Fin n) k ⧸ q) :=
    (ringKrullDim_eq_of_isIntegral_injective
      (R := (MvPolynomial (Fin s) k) ⧸ q₀)
      (S := (MvPolynomial (Fin n) k ⧸ p) ⧸ q') ψ hψ_inj hψ_int).trans
      (ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hle))
  have hA_eq : (q'.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin n) k ⧸ q) =
      ringKrullDim (MvPolynomial (Fin n) k ⧸ p) := by
    refine le_antisymm ?_ ?_
    · rw [← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hle)]
      exact ideal_height_add_ringKrullDim_quotient_le q'
    · rw [hdim_A, ← mvPolynomial_prime_height_add_ringKrullDim_quotient k s q₀, hdim_q']
      exact add_le_add_left (WithBot.coe_le_coe.mpr (height_under_le_of_hasGoingDown q')) _
  have hp_eq := mvPolynomial_prime_height_add_ringKrullDim_quotient k n p
  have hq_eq := mvPolynomial_prime_height_add_ringKrullDim_quotient k n q
  have hdim_q_ne_top : ringKrullDim (MvPolynomial (Fin n) k ⧸ q) ≠ ⊤ := by
    have hle_n : ringKrullDim (MvPolynomial (Fin n) k ⧸ q) ≤ (n : WithBot ℕ∞) := by
      rw [← mvPolynomial_ringKrullDim k n]
      exact ringKrullDim_quotient_le q
    refine ne_top_of_le_ne_top ?_ hle_n
    intro htop
    have : (n : ℕ∞) = ⊤ := WithBot.coe_inj.mp htop
    exact ENat.natCast_ne_top n this
  have hdim_q_ne_bot : ringKrullDim (MvPolynomial (Fin n) k ⧸ q) ≠ ⊥ :=
    ringKrullDim_eq_bot_iff_subsingleton.not.mpr
      (not_subsingleton_iff_nontrivial.mpr (Ideal.Quotient.nontrivial_iff.mpr ‹q.IsPrime›.ne_top))
  cases hd : ringKrullDim (MvPolynomial (Fin n) k ⧸ q) with
  | bot => exact absurd hd hdim_q_ne_bot
  | coe d =>
    cases d with
    | top => exact absurd hd hdim_q_ne_top
    | coe dNat =>
      have h1 : (q.height : WithBot ℕ∞) + ((dNat : ℕ∞) : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) := by
        simpa [hd] using hq_eq
      have h2 : (p.height : WithBot ℕ∞) + ((q'.height : WithBot ℕ∞) + ((dNat : ℕ∞) : WithBot ℕ∞)) =
          ((n : ℕ∞) : WithBot ℕ∞) := by
        have hstep : ((q'.height : WithBot ℕ∞) + ((dNat : ℕ∞) : WithBot ℕ∞)) =
            ringKrullDim (MvPolynomial (Fin n) k ⧸ p) := by simpa [hd] using hA_eq
        rw [hstep]
        simpa using hp_eq
      have h1' : q.height + (dNat : ℕ∞) = (n : ℕ∞) :=
        WithBot.coe_inj.mp (by rw [← WithBot.coe_add] at h1; exact h1)
      have h2' : p.height + q'.height + (dNat : ℕ∞) = (n : ℕ∞) := by
        rw [← add_assoc, ← WithBot.coe_add, ← WithBot.coe_add] at h2
        exact WithBot.coe_inj.mp h2
      cases hqh : q.height with
      | top =>
        rw [hqh] at h1'
        exact absurd h1' (by simp)
      | coe a =>
        cases hpqh : p.height + q'.height with
        | top =>
          rw [hpqh] at h2'
          exact absurd h2' (by simp)
        | coe b =>
          rw [hqh] at h1'
          rw [hpqh] at h2'
          norm_cast at h1' h2'
          have : a = b := by omega
          simp [this]

end KrullDimAndCatenarity

section HomogeneousHeight

variable {K : Type*} [Field K]

lemma mem_irrelevantIdeal_iff {h : ℕ} (f : MvPolynomial (Fin h) K) :
    f ∈ irrelevantIdeal K h ↔ MvPolynomial.constantCoeff f = 0 := by
  constructor
  · intro hf
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
      (fun a _ _ hb => by simp [hb]) hf
    rintro _ ⟨i, rfl⟩
    simp
  · intro h0
    have hsub : f = ∑ d ∈ f.support, MvPolynomial.monomial d (f.coeff d) := f.as_sum
    rw [hsub]
    refine Ideal.sum_mem _ fun d hd => ?_
    have hd0 : d ≠ 0 := by
      intro hzero
      subst hzero
      exact (MvPolynomial.mem_support_iff.mp hd) (by simpa [MvPolynomial.constantCoeff_eq] using h0)
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hd0
    have hpos : 0 < d i := Nat.pos_of_ne_zero (by simpa using hi)
    have hmon : MvPolynomial.monomial d (f.coeff d) =
        MvPolynomial.monomial (d - Finsupp.single i 1) (f.coeff d) * MvPolynomial.X i := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      have hd_eq : d = d - Finsupp.single i 1 + Finsupp.single i 1 := by
        ext j
        by_cases hji : j = i
        · subst hji; simp; omega
        · simp [Ne.symm hji]
      rw [← hd_eq]
    rw [hmon]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

lemma irrelevantIdeal_ne_top (h : ℕ) : irrelevantIdeal K h ≠ ⊤ := by
  intro htop
  have h1 : (1 : MvPolynomial (Fin h) K) ∈ irrelevantIdeal K h := htop ▸ Submodule.mem_top
  rw [mem_irrelevantIdeal_iff, map_one] at h1
  exact one_ne_zero h1

/-- Homogeneous component of a product of two polynomials equals the antidiagonal sum. -/
private lemma homogeneousComponent_mul_eq {h : ℕ} (n : ℕ) (a b : MvPolynomial (Fin h) K) :
    MvPolynomial.homogeneousComponent n (a * b) =
      ∑ k ∈ Finset.antidiagonal n,
        MvPolynomial.homogeneousComponent k.1 a * MvPolynomial.homogeneousComponent k.2 b := by
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
  split_ifs with hd
  · rw [MvPolynomial.coeff_mul]
    simp_rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_homogeneousComponent]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_sum : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
    let d1 : ℕ := p.1.degree
    let d2 : ℕ := p.2.degree
    have hd12 : d1 + d2 = n := by
      have : d.degree = d1 + d2 := by
        rw [← hp_sum, map_add]
      rw [← this]
      exact hd
    rw [Finset.sum_eq_single (d1, d2)]
    · simp [d1, d2]
    · intro k _ hk
      by_cases h1 : d1 = k.1
      · by_cases h2 : d2 = k.2
        · exfalso; exact hk (Prod.ext h1.symm h2.symm)
        · simp [d2, h2]
      · simp [d1, h1]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr hd12) hnot
  · symm
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_sum : k.1 + k.2 = n := Finset.mem_antidiagonal.mp hk
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    split_ifs with h1 h2
    · exfalso
      have hp_sum : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
      have htot : d.degree = p.1.degree + p.2.degree := by rw [← hp_sum, map_add]
      exact hd (by omega)
    · simp
    · simp
    · simp

/-- Every minimal prime of a homogeneous ideal in `K[X_0, …, X_{h-1}]` is homogeneous. -/
lemma mem_minimalPrimes_isHomogeneous {h : ℕ} {I p : Ideal (MvPolynomial (Fin h) K)}
    (hI : IsHomogeneousIdeal I) (hp : p ∈ I.minimalPrimes) :
    IsHomogeneousIdeal p := by
  have hp_prime : p.IsPrime := hp.1.1
  let pStar : Ideal (MvPolynomial (Fin h) K) :=
    { carrier := { f | ∀ n, MvPolynomial.homogeneousComponent n f ∈ p }
      add_mem' := fun ha hb n => by rw [map_add]; exact p.add_mem (ha n) (hb n)
      zero_mem' := fun n => by rw [map_zero]; exact p.zero_mem
      smul_mem' := fun r f hf n => by
        change MvPolynomial.homogeneousComponent n (r * f) ∈ p
        rw [homogeneousComponent_mul_eq]
        exact p.sum_mem fun k _ => p.mul_mem_left _ (hf k.2) }
  have hpStar_le : pStar ≤ p := fun f hf => by
    rw [← MvPolynomial.sum_homogeneousComponent f]
    exact p.sum_mem fun i _ => hf i
  have hI_le : I ≤ pStar := fun f hf n => hp.1.2 (hI f hf n)
  have hpStar_prime : pStar.IsPrime := by
    refine ⟨fun htop => hp_prime.ne_top (eq_top_iff.mpr (htop ▸ hpStar_le)), fun {a b} hab => ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨ha, hb⟩ := hnot
    have ha_ex : ∃ i, MvPolynomial.homogeneousComponent i a ∉ p := by
      by_contra hall; push Not at hall; exact ha hall
    have hb_ex : ∃ j, MvPolynomial.homogeneousComponent j b ∉ p := by
      by_contra hall; push Not at hall; exact hb hall
    classical
    let i₀ := Nat.find ha_ex
    let j₀ := Nat.find hb_ex
    have hi₀ : MvPolynomial.homogeneousComponent i₀ a ∉ p := Nat.find_spec ha_ex
    have hj₀ : MvPolynomial.homogeneousComponent j₀ b ∉ p := Nat.find_spec hb_ex
    have hi_lt : ∀ i < i₀, MvPolynomial.homogeneousComponent i a ∈ p := fun i hi =>
      not_not.mp (Nat.find_min ha_ex hi)
    have hj_lt : ∀ j < j₀, MvPolynomial.homogeneousComponent j b ∈ p := fun j hj =>
      not_not.mp (Nat.find_min hb_ex hj)
    have hab_n : MvPolynomial.homogeneousComponent (i₀ + j₀) (a * b) ∈ p := hab (i₀ + j₀)
    rw [homogeneousComponent_mul_eq] at hab_n
    have hmem_diag : (i₀, j₀) ∈ Finset.antidiagonal (i₀ + j₀) :=
      Finset.mem_antidiagonal.mpr rfl
    have hrest : ∑ k ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀),
        MvPolynomial.homogeneousComponent k.1 a * MvPolynomial.homogeneousComponent k.2 b ∈ p := by
      refine p.sum_mem fun k hk => ?_
      have hsum : k.1 + k.2 = i₀ + j₀ := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hk)
      have hne : k ≠ (i₀, j₀) := Finset.ne_of_mem_erase hk
      by_cases h1 : k.1 < i₀
      · exact p.mul_mem_right _ (hi_lt k.1 h1)
      · have h2 : k.2 < j₀ := by
          by_contra hge
          apply hne
          exact Prod.ext (by omega) (by omega)
        exact p.mul_mem_left _ (hj_lt k.2 h2)
    have hsplit : ∑ k ∈ Finset.antidiagonal (i₀ + j₀),
        MvPolynomial.homogeneousComponent k.1 a * MvPolynomial.homogeneousComponent k.2 b =
        MvPolynomial.homogeneousComponent i₀ a * MvPolynomial.homogeneousComponent j₀ b +
        ∑ k ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀),
          MvPolynomial.homogeneousComponent k.1 a * MvPolynomial.homogeneousComponent k.2 b :=
      (Finset.add_sum_erase _ _ hmem_diag).symm
    rw [hsplit] at hab_n
    have hprod : MvPolynomial.homogeneousComponent i₀ a * MvPolynomial.homogeneousComponent j₀ b ∈ p := by
      have hsub := p.sub_mem hab_n hrest
      rwa [add_sub_cancel_right] at hsub
    exact (hp_prime.mem_or_mem hprod).elim hi₀ hj₀
  have hp_eq : p = pStar := le_antisymm (hp.2 ⟨hpStar_prime, hI_le⟩ hpStar_le) hpStar_le
  rw [hp_eq]
  intro f hf n m
  by_cases hmn : m = n
  · subst hmn
    have hself : MvPolynomial.homogeneousComponent m (MvPolynomial.homogeneousComponent m f) =
        MvPolynomial.homogeneousComponent m f := by
      ext d
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      split_ifs <;> rfl
    rw [hself]
    exact hf m
  · have hzero : MvPolynomial.homogeneousComponent m (MvPolynomial.homogeneousComponent n f) = 0 := by
      ext d
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent,
        AddMonoidAlgebra.coeff_zero]
      split_ifs with h1 h2
      · exfalso; exact hmn (h1.symm.trans h2)
      · rfl
      · rfl
    rw [hzero]
    exact p.zero_mem

/-- Every proper homogeneous ideal in `K[X_0, …, X_{h-1}]` is contained in `irrelevantIdeal K h`. -/
lemma isHomogeneousIdeal_le_irrelevantIdeal {h : ℕ} {I : Ideal (MvPolynomial (Fin h) K)}
    (hI : IsHomogeneousIdeal I) (hne : I ≠ ⊤) :
    I ≤ irrelevantIdeal K h := by
  intro f hf
  rw [mem_irrelevantIdeal_iff]
  have h0 : MvPolynomial.homogeneousComponent 0 f ∈ I := hI f hf 0
  rw [MvPolynomial.homogeneousComponent_zero] at h0
  by_contra hc
  exact hne (Ideal.eq_top_of_isUnit_mem I h0 (IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr hc)))

/-- Helper: any proper ideal has a minimal prime attaining its height. -/
lemma exists_minimalPrime_height_eq {R : Type*} [CommRing R] (I : Ideal R) (hI : I ≠ ⊤) :
    ∃ p ∈ I.minimalPrimes, p.height = I.height := by
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  have hM_prime : M.IsPrime := hM.isPrime
  obtain ⟨p₀, hp₀, _⟩ := Ideal.exists_minimalPrimes_le hIM
  let S : Set ℕ∞ := Ideal.height '' I.minimalPrimes
  have hne : S.Nonempty := ⟨p₀.height, p₀, hp₀, rfl⟩
  let m := WellFounded.min wellFounded_lt S hne
  have hm_mem : m ∈ S := WellFounded.min_mem wellFounded_lt S hne
  obtain ⟨p, hp, hpeq⟩ := hm_mem
  refine ⟨p, hp, ?_⟩
  rw [Ideal.height_eq_inf_minimalPrimes (I := I)]
  refine le_antisymm ?_ (iInf₂_le p hp)
  refine le_iInf₂ fun q hq => ?_
  rw [hpeq]
  exact not_lt.mp (fun hlt => WellFounded.not_lt_min wellFounded_lt S ⟨q, hq, rfl⟩ hlt)

/-- **Adding `s.card` positive-degree polynomials to a homogeneous ideal increases height by at most `s.card`.** -/
theorem homogeneous_ideal_height_sup_span_le {h : ℕ}
    (I : Ideal (MvPolynomial (Fin h) K)) (hI : IsHomogeneousIdeal I) (hI_top : I ≠ ⊤)
    (s : Finset (MvPolynomial (Fin h) K)) (hs : ∀ g ∈ s, g ∈ irrelevantIdeal K h) :
    (I ⊔ Ideal.span (s : Set (MvPolynomial (Fin h) K))).height ≤ I.height + s.card := by
  classical
  obtain ⟨p, hp_min, hp_ht⟩ := exists_minimalPrime_height_eq I hI_top
  have hp_prime : p.IsPrime := hp_min.1.1
  have hp_hom : IsHomogeneousIdeal p := mem_minimalPrimes_isHomogeneous hI hp_min
  have hp_irr : p ≤ irrelevantIdeal K h := isHomogeneousIdeal_le_irrelevantIdeal hp_hom hp_prime.ne_top
  have hsup_irr : p ⊔ Ideal.span (s : Set _) ≤ irrelevantIdeal K h :=
    sup_le hp_irr (Ideal.span_le.mpr hs)
  have hirr_prime : (irrelevantIdeal K h).IsPrime := by
    have hker : irrelevantIdeal K h = RingHom.ker (MvPolynomial.constantCoeff (R := K) (σ := Fin h)) := by
      ext f; simp [mem_irrelevantIdeal_iff]
    rw [hker]
    exact RingHom.ker_isPrime _
  obtain ⟨q, hq_min, _⟩ := Ideal.exists_minimalPrimes_le hsup_irr
  have hq_prime : q.IsPrime := hq_min.1.1
  have hp_le_q : p ≤ q := le_trans le_sup_left hq_min.1.2
  have hJ_le_q : I ⊔ Ideal.span (s : Set _) ≤ q :=
    sup_le (le_trans hp_min.1.2 hp_le_q) (le_trans le_sup_right hq_min.1.2)
  have hJ_ht : (I ⊔ Ideal.span (s : Set _)).height ≤ q.height := Ideal.height_mono hJ_le_q
  let q' := q.map (Ideal.Quotient.mk p)
  have hq'_prime : q'.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hp_le_q
  have hq'_min : q' ∈ (Ideal.span (Ideal.Quotient.mk p '' (s : Set _))).minimalPrimes := by
    refine ⟨⟨hq'_prime, ?_⟩, ?_⟩
    · rw [← Ideal.map_span]
      exact Ideal.map_mono (le_trans le_sup_right hq_min.1.2)
    · rintro r' ⟨hr'_prime, hsr'⟩ hr'q'
      let r := r'.comap (Ideal.Quotient.mk p)
      have hr_prime : r.IsPrime := inferInstance
      have hp_le_r : p ≤ r := by
        intro x hx
        change Ideal.Quotient.mk p x ∈ r'
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact r'.zero_mem
      have hs_le_r : Ideal.span (s : Set _) ≤ r := by
        rw [Ideal.span_le]
        intro x hx
        exact hsr' (Ideal.subset_span ⟨x, hx, rfl⟩)
      have hr_le_q : r ≤ q := by
        have h1 : r ≤ q'.comap (Ideal.Quotient.mk p) := Ideal.comap_mono hr'q'
        have h2 : q'.comap (Ideal.Quotient.mk p) = q := by
          rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
          have hker : RingHom.ker (Ideal.Quotient.mk p) = p := Ideal.mk_ker
          change q ⊔ RingHom.ker (Ideal.Quotient.mk p) = q
          rw [hker, sup_eq_left.mpr hp_le_q]
        exact h2 ▸ h1
      have hqr : q ≤ r := hq_min.2 ⟨hr_prime, sup_le hp_le_r hs_le_r⟩ hr_le_q
      have : q' ≤ r.map (Ideal.Quotient.mk p) := Ideal.map_mono hqr
      rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at this
  have hq'_ht : q'.height ≤ s.card := by
    have h1 : q'.height ≤ (s.image (Ideal.Quotient.mk p)).card := by
      have hspan : Ideal.span ((s.image (Ideal.Quotient.mk p) : Finset _) : Set _) =
          Ideal.span (Ideal.Quotient.mk p '' (s : Set _)) := by
        rw [Finset.coe_image]
      rw [← hspan] at hq'_min
      exact Ideal.height_le_card_of_mem_minimalPrimes_span_finset hq'_min
    exact le_trans h1 (by exact_mod_cast Finset.card_image_le)
  have hcat := mvPolynomial_prime_height_add_height_quotient K h p q hp_le_q
  calc (I ⊔ Ideal.span (s : Set _)).height
      ≤ q.height := hJ_ht
    _ = p.height + q'.height := hcat
    _ ≤ I.height + s.card := by rw [hp_ht]; exact add_le_add_right hq'_ht _

/-- Restricting an ideal in `K[X_0, …, X_{h-1}]` along a quotient by `L.card` elements drops height
by at most `L.card`. -/
theorem ideal_height_le_map_quotient_add_card {h : ℕ}
    (I : Ideal (MvPolynomial (Fin h) K)) (L : Finset (MvPolynomial (Fin h) K))
    (hIL_top : I ⊔ Ideal.span (L : Set _) ≠ ⊤) :
    I.height ≤ (I.map (Ideal.Quotient.mk (Ideal.span (L : Set _)))).height + L.card := by
  set J : Ideal (MvPolynomial (Fin h) K) := Ideal.span (L : Set (MvPolynomial (Fin h) K))
  set I' : Ideal (MvPolynomial (Fin h) K ⧸ J) := I.map (Ideal.Quotient.mk J)
  have hI'_top : I' ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Fin h) K ⧸ J) ∈ I' := htop ▸ Submodule.mem_top
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
    obtain ⟨a, ha, ha1⟩ := h1
    have hsub : 1 - a ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, ha1, sub_self]
    have h1mem : (1 : MvPolynomial (Fin h) K) ∈ I ⊔ J := by
      have hadd := (I ⊔ J).add_mem (Ideal.mem_sup_left ha) (Ideal.mem_sup_right hsub)
      rwa [add_sub_cancel] at hadd
    exact hIL_top ((Ideal.eq_top_iff_one _).mpr h1mem)
  obtain ⟨q', hq'_min, hq'_ht⟩ := exists_minimalPrime_height_eq I' hI'_top
  have hq'_prime : q'.IsPrime := hq'_min.1.1
  set q : Ideal (MvPolynomial (Fin h) K) := q'.comap (Ideal.Quotient.mk J)
  have hq_prime : q.IsPrime := inferInstance
  have hJ_le_q : J ≤ q := by
    intro x hx
    change Ideal.Quotient.mk J x ∈ q'
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact q'.zero_mem
  have hI_le_q : I ≤ q := fun x hx => hq'_min.1.2 (Ideal.mem_map_of_mem _ hx)
  have hq_map : q.map (Ideal.Quotient.mk J) = q' :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q'
  have hstep : q.height ≤ q'.height + (L : Set (MvPolynomial (Fin h) K)).encard := by
    have hsub : (L : Set (MvPolynomial (Fin h) K)) ⊆ (q : Set (MvPolynomial (Fin h) K)) :=
      Ideal.span_le.mp hJ_le_q
    have h := Ideal.height_le_height_add_encard_of_subset (L : Set (MvPolynomial (Fin h) K)) hsub
    rwa [hq_map] at h
  calc I.height ≤ q.height := Ideal.height_mono hI_le_q
    _ ≤ q'.height + (L : Set (MvPolynomial (Fin h) K)).encard := hstep
    _ = I'.height + L.card := by rw [hq'_ht, Set.encard_coe_eq_coe_finsetCard]

end HomogeneousHeight

section TranscendenceDegree

/-- The transcendence degree of `FractionRing (MvPolynomial (Fin N) k ⧸ p)` over `k` equals
`N - p.height.toNat`. -/
theorem trdeg_fractionRing_mvPolynomial_quotient (k : Type*) [Field k] (N : ℕ)
    (p : Ideal (MvPolynomial (Fin N) k)) [p.IsPrime] :
    let A := MvPolynomial (Fin N) k ⧸ p
    let K := FractionRing A
    Algebra.trdeg k K = ((N - p.height.toNat : ℕ) : Cardinal) := by
  intro A K
  have hA_dom : IsDomain A := Ideal.Quotient.isDomain p
  obtain ⟨s, _, φ, hφ_inj, hφ_int⟩ := exists_integral_inj_algHom_of_quotient p ‹p.IsPrime›.ne_top
  have hdim_A : ringKrullDim A = (s : WithBot ℕ∞) := by
    rw [← ringKrullDim_eq_of_isIntegral_injective φ.toRingHom hφ_inj hφ_int,
      mvPolynomial_ringKrullDim]
  have hp_eq := mvPolynomial_prime_height_add_ringKrullDim_quotient k N p
  rw [hdim_A] at hp_eq
  have hs_eq : s = N - p.height.toNat := by
    have h1 : p.height + (s : ℕ∞) = (N : ℕ∞) := WithBot.coe_inj.mp (by simpa using hp_eq)
    cases hh : p.height with
    | top => rw [hh] at h1; simp at h1
    | coe c =>
      rw [hh] at h1
      norm_cast at h1
      simp only [ENat.toNat_natCast]
      omega
  rw [← hs_eq]
  let x : Fin s → K := fun i => algebraMap A K (φ (MvPolynomial.X i))
  have hx_indep : AlgebraicIndependent k x := by
    rw [algebraicIndependent_iff]
    intro f hf
    have hcomp : MvPolynomial.aeval x f = algebraMap A K (φ f) := by
      have : MvPolynomial.aeval x = (IsScalarTower.toAlgHom k A K).comp φ := by
        ext i; simp [x]
      rw [this]; rfl
    rw [hcomp] at hf
    exact hφ_inj (IsFractionRing.injective A K (by simpa using hf))
  have hx_alg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) K := by
    let R := Algebra.adjoin k (Set.range x)
    let F := IntermediateField.adjoin k (Set.range x)
    let ιRF : R →+* F :=
      { toFun := fun r => ⟨r.1, (Algebra.adjoin_le_iff.mpr (IntermediateField.subset_adjoin k _)) r.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    algebraize [ιRF]
    have htower : IsScalarTower R F K :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hA_int : ∀ a : A, IsIntegral R (algebraMap A K a) := by
      intro a
      obtain ⟨q, hq_monic, hq_eval⟩ := hφ_int a
      let g : MvPolynomial (Fin s) k →ₐ[k] R :=
        MvPolynomial.aeval (fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)
      have hg_val : ∀ u, ((g u : R) : K) = algebraMap A K (φ u) := by
        intro u
        have h1 : (Subalgebra.val _).comp g = (IsScalarTower.toAlgHom k A K).comp φ := by
          ext i; simp [g, x]
        exact AlgHom.congr_fun h1 u
      refine ⟨q.map g.toRingHom, hq_monic.map g.toRingHom, ?_⟩
      rw [Polynomial.eval₂_map]
      have hmap : (algebraMap R K).comp g.toRingHom = (algebraMap A K).comp φ.toRingHom := by
        ext u <;> exact hg_val _
      rw [hmap, ← Polynomial.hom_eval₂, hq_eval, map_zero]
    have hA_intF : ∀ a : A, IsIntegral F (algebraMap A K a) := fun a =>
      (hA_int a).tower_top
    have hK_algF : Algebra.IsAlgebraic F K := by
      refine ⟨fun z => ?_⟩
      obtain ⟨a, b, _, hdiv⟩ := IsFractionRing.div_surjective (A := A) z
      rw [← hdiv, div_eq_mul_inv]
      have ha : IsAlgebraic F (algebraMap A K a) := (hA_intF a).isAlgebraic
      have hb : IsAlgebraic F (algebraMap A K b) := (hA_intF b).isAlgebraic
      have hbinv : IsAlgebraic F (algebraMap A K b)⁻¹ := hb.inv
      exact (ha.isIntegral.mul hbinv.isIntegral).isAlgebraic
    have hF_alg : Algebra.IsAlgebraic R F := by
      refine ⟨fun w => ?_⟩
      have hw_mem : (w : K) ∈ Subfield.closure (R : Set K) := by
        have hsub : F.toSubfield ≤ Subfield.closure (R : Set K) := by
          rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
          rintro y (⟨c, rfl⟩ | hy)
          · exact Subfield.subset_closure (R.algebraMap_mem c)
          · exact Subfield.subset_closure (Algebra.subset_adjoin hy)
        exact hsub w.2
      rw [Subfield.mem_closure_iff] at hw_mem
      obtain ⟨u, hu, v, hv, huv⟩ := hw_mem
      have hu_mem : u ∈ R := by
        change u ∈ R.toSubring
        rwa [← Subring.closure_eq R.toSubring]
      have hv_mem : v ∈ R := by
        change v ∈ R.toSubring
        rwa [← Subring.closure_eq R.toSubring]
      by_cases hv0 : v = 0
      · rw [hv0, div_zero] at huv
        have hw0 : w = 0 := Subtype.ext huv.symm
        rw [hw0]; exact isAlgebraic_zero
      · refine ⟨Polynomial.C ⟨v, hv_mem⟩ * Polynomial.X - Polynomial.C ⟨u, hu_mem⟩, ?_, ?_⟩
        · intro h0
          have hc := congrArg (fun g : Polynomial R => g.coeff 1) h0
          simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
            mul_one, Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at hc
          exact hv0 (congrArg Subtype.val hc)
        · apply Subtype.ext
          rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C]
          change v * (w : K) - u = 0
          rw [← huv, mul_div_cancel₀ _ hv0, sub_self]
    exact Algebra.IsAlgebraic.trans R F K
  have hx_tb : IsTranscendenceBasis k x :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hx_indep, hx_alg⟩
  have htr := hx_tb.lift_cardinalMk_eq_trdeg
  simpa using htr.symm

end TranscendenceDegree

section Derivations

/-- Lift any `k`-derivation `d : Derivation k R R` to `Localization M` via the quotient rule
`D(r / s) = (s * d r - r * d s) / s^2`. -/
def derivationLocalization {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (M : Submonoid R) (d : Derivation k R R) :
    Derivation k (Localization M) (Localization M) := by
  have hwell : ∀ (r₁ : R) (s₁ : M) (r₂ : R) (s₂ : M),
      Localization.r M (r₁, s₁) (r₂, s₂) →
      Localization.mk ((s₁ : R) * d r₁ - r₁ * d s₁) (s₁ * s₁) =
        Localization.mk ((s₂ : R) * d r₂ - r₂ * d s₂) (s₂ * s₂) := by
    intro r₁ s₁ r₂ s₂ h
    rw [Localization.r_iff_exists] at h
    obtain ⟨t, ht⟩ := h
    have hmul : (t : R) * (s₂ : R) * r₁ = (t : R) * (s₁ : R) * r₂ := by
      have : (t : R) * ((s₂ : R) * r₁) = (t : R) * ((s₁ : R) * r₂) := by simpa [mul_comm] using ht
      linear_combination this
    apply Localization.mk_eq_mk_iff.mpr
    rw [Localization.r_iff_exists]
    refine ⟨t * t, ?_⟩
    have hkey : (t : R) * (s₁ : R) * (s₂ : R) *
        (d ((t : R) * (s₂ : R) * r₁) - d ((t : R) * (s₁ : R) * r₂)) = 0 := by
      rw [hmul, sub_self, mul_zero]
    simp only [Derivation.leibniz, smul_eq_mul] at hkey
    push_cast
    linear_combination hkey + (d t * (s₁ : R) * (s₂ : R) + (t : R) * (s₁ : R) * d s₂ +
      (t : R) * d s₁ * (s₂ : R)) * (by linear_combination -hmul :
        (t : R) * (s₁ : R) * r₂ - (t : R) * (s₂ : R) * r₁ = 0)
  let toFun : Localization M → Localization M := fun z =>
    Localization.liftOn z (fun r s => Localization.mk ((s : R) * d r - r * d s) (s * s))
      (fun {a b c d'} h => hwell a c b d' h)
  refine
    { toFun := toFun
      map_add' := fun x y => by
        refine Localization.induction_on₂ x y fun p q => ?_
        rcases p with ⟨r₁, s₁⟩; rcases q with ⟨r₂, s₂⟩
        change toFun (Localization.mk r₁ s₁ + Localization.mk r₂ s₂) =
          toFun (Localization.mk r₁ s₁) + toFun (Localization.mk r₂ s₂)
        rw [Localization.add_mk]
        simp only [toFun, Localization.liftOn_mk, Localization.add_mk]
        apply Localization.mk_eq_mk_iff.mpr
        rw [Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [Submonoid.coe_one, Submonoid.coe_mul, one_mul, map_add, Derivation.leibniz,
          smul_eq_mul]
        ring
      map_smul' := fun c x => by
        refine Localization.induction_on x fun p => ?_
        rcases p with ⟨r, s⟩
        change toFun (c • Localization.mk r s) = c • toFun (Localization.mk r s)
        rw [Localization.smul_mk]
        simp only [toFun, Localization.liftOn_mk, Localization.smul_mk]
        apply Localization.mk_eq_mk_iff.mpr
        rw [Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [Submonoid.coe_one, Submonoid.coe_mul, one_mul, d.map_smul, smul_sub,
          smul_mul_assoc, mul_smul_comm]
      map_one_eq_zero' := by
        show toFun (1 : Localization M) = 0
        have h1 : (1 : Localization M) = Localization.mk 1 1 := by
          rw [← map_one (algebraMap R (Localization M)), ← Localization.mk_one_eq_algebraMap]
        rw [h1]
        simp only [toFun, Localization.liftOn_mk, Submonoid.coe_one, Derivation.map_one_eq_zero,
          mul_zero, sub_self]
        exact Localization.mk_zero _
      leibniz' := fun x y => by
        refine Localization.induction_on₂ x y fun p q => ?_
        rcases p with ⟨r₁, s₁⟩; rcases q with ⟨r₂, s₂⟩
        show toFun (Localization.mk r₁ s₁ * Localization.mk r₂ s₂) =
          Localization.mk r₁ s₁ • toFun (Localization.mk r₂ s₂) +
          Localization.mk r₂ s₂ • toFun (Localization.mk r₁ s₁)
        rw [Localization.mk_mul, smul_eq_mul, smul_eq_mul]
        simp only [toFun, Localization.liftOn_mk, Localization.mk_mul, Localization.add_mk]
        apply Localization.mk_eq_mk_iff.mpr
        rw [Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp only [Submonoid.coe_one, Submonoid.coe_mul, one_mul, Derivation.leibniz, smul_eq_mul]
        ring }

@[simp]
lemma derivationLocalization_algebraMap {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (M : Submonoid R) (d : Derivation k R R) (r : R) :
    derivationLocalization M d (algebraMap R (Localization M) r) =
      algebraMap R (Localization M) (d r) := by
  have h1 : algebraMap R (Localization M) r = Localization.mk r 1 :=
    (Localization.mk_one_eq_algebraMap r).symm
  have h2 : algebraMap R (Localization M) (d r) = Localization.mk (d r) 1 :=
    (Localization.mk_one_eq_algebraMap (d r)).symm
  rw [h1, h2]
  dsimp [derivationLocalization]
  rw [Localization.liftOn_mk]
  simp

/-- Transport a `k`-derivation along a `k`-algebra isomorphism `e : A ≃ₐ[k] B`. -/
def derivationEquiv {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) (d : Derivation k A A) :
    Derivation k B B where
  toFun b := e (d (e.symm b))
  map_add' x y := by simp
  map_smul' c x := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [Derivation.leibniz, smul_eq_mul]

@[simp]
lemma derivationEquiv_apply {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) (d : Derivation k A A) (a : A) :
    derivationEquiv e d (e a) = e (d a) := by
  simp [derivationEquiv]

/-- **Lift any `k`-derivation across a finite separable field extension** (works in ALL
characteristics, including characteristic `p > 0`). -/
theorem exists_derivation_lift_of_isSeparable {k F K : Type*} [Field k] [Field F] [Field K]
    [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K]
    (d : Derivation k F F) :
    ∃ D : Derivation k K K, ∀ x : F, D (algebraMap F K x) = algebraMap F K (d x) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F K
  let P : Polynomial F := minpoly F α
  have hα_int : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hP_sep : P.Separable := Algebra.IsSeparable.isSeparable F α
  have hP_deriv_ne : Polynomial.aeval α (Polynomial.derivative P) ≠ 0 := by
    intro hzero
    have hdvd : P ∣ Polynomial.derivative P := minpoly.dvd F α hzero
    have hcop : IsCoprime P (Polynomial.derivative P) := hP_sep
    have hu : IsUnit P := hcop.isUnit_of_dvd' dvd_rfl hdvd
    exact (minpoly.irreducible hα_int).not_isUnit hu
  let evalCoeffs : Polynomial F → K := fun f =>
    ∑ i ∈ f.support, algebraMap F K (d (f.coeff i)) * α ^ i
  have heval_add : ∀ f g : Polynomial F, evalCoeffs (f + g) = evalCoeffs f + evalCoeffs g := by
    intro f g
    simp only [evalCoeffs]
    have h1 : ∑ i ∈ (f + g).support, algebraMap F K (d ((f + g).coeff i)) * α ^ i =
        ∑ i ∈ f.support ∪ g.support, algebraMap F K (d ((f + g).coeff i)) * α ^ i :=
      Finset.sum_subset Polynomial.support_add fun i _ hi => by
        rw [Polynomial.notMem_support_iff.mp hi, map_zero, map_zero, zero_mul]
    have h2 : ∑ i ∈ f.support, algebraMap F K (d (f.coeff i)) * α ^ i =
        ∑ i ∈ f.support ∪ g.support, algebraMap F K (d (f.coeff i)) * α ^ i :=
      Finset.sum_subset Finset.subset_union_left fun i _ hi => by
        rw [Polynomial.notMem_support_iff.mp hi, map_zero, map_zero, zero_mul]
    have h3 : ∑ i ∈ g.support, algebraMap F K (d (g.coeff i)) * α ^ i =
        ∑ i ∈ f.support ∪ g.support, algebraMap F K (d (g.coeff i)) * α ^ i :=
      Finset.sum_subset Finset.subset_union_right fun i _ hi => by
        rw [Polynomial.notMem_support_iff.mp hi, map_zero, map_zero, zero_mul]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_add, map_add, map_add, add_mul]
  have heval_mon : ∀ (n : ℕ) (a : F),
      evalCoeffs (Polynomial.monomial n a) = algebraMap F K (d a) * α ^ n := by
    intro n a
    by_cases ha : a = 0
    · subst ha; simp [evalCoeffs]
    · simp [evalCoeffs, Polynomial.support_monomial n ha]
  have heval_mul : ∀ f g : Polynomial F,
      evalCoeffs (f * g) =
        Polynomial.aeval α f * evalCoeffs g + Polynomial.aeval α g * evalCoeffs f := by
    intro f g
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [add_mul, heval_add, hp, hq, map_add, heval_add]; ring
    | monomial n a =>
      induction g using Polynomial.induction_on' with
      | add p q hp hq => rw [mul_add, heval_add, hp, hq, map_add, heval_add]; ring
      | monomial m b =>
        rw [Polynomial.monomial_mul_monomial, heval_mon, heval_mon, heval_mon,
          Polynomial.aeval_monomial, Polynomial.aeval_monomial, Derivation.leibniz]
        simp only [smul_eq_mul, map_add, map_mul, pow_add]
        ring
  have heval_smul : ∀ (r : k) (f : Polynomial F), evalCoeffs (r • f) = r • evalCoeffs f := by
    intro r f
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [smul_add, heval_add, hp, hq, heval_add, smul_add]
    | monomial n a =>
      have hmon : r • Polynomial.monomial n a = Polynomial.monomial n (r • a) := by
        ext m
        rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
        by_cases hnm : n = m
        · subst hnm; simp
        · simp [hnm]
      rw [hmon, heval_mon, heval_mon, d.map_smul, Algebra.smul_def, Algebra.smul_def,
        map_mul, ← IsScalarTower.algebraMap_apply k F K, mul_assoc]
  let c : K := - evalCoeffs P / Polynomial.aeval α (Polynomial.derivative P)
  let δ : Polynomial F → K := fun f =>
    evalCoeffs f + Polynomial.aeval α (Polynomial.derivative f) * c
  have hδ_add : ∀ f g, δ (f + g) = δ f + δ g := fun f g => by
    simp only [δ, heval_add, map_add]; ring
  have hδ_sub : ∀ f g, δ (f - g) = δ f - δ g := fun f g => by
    have h1 := hδ_add (f - g) g
    rw [sub_add_cancel] at h1
    linear_combination -h1
  have hδ_smul : ∀ (r : k) f, δ (r • f) = r • δ f := fun r f => by
    simp only [δ, heval_smul, smul_add]
    congr 1
    have hderiv : Polynomial.derivative (r • f) = r • Polynomial.derivative f := by
      rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply k F (Polynomial F),
        Polynomial.algebraMap_eq, Polynomial.derivative_C_mul]
    rw [hderiv, Algebra.smul_def, Algebra.smul_def,
      IsScalarTower.algebraMap_apply k F (Polynomial F), Polynomial.algebraMap_eq, map_mul,
      Polynomial.aeval_C, ← IsScalarTower.algebraMap_apply k F K, mul_assoc]
  have hδ_one : δ 1 = 0 := by
    have h1 : (1 : Polynomial F) = Polynomial.monomial 0 1 := by simp
    change evalCoeffs 1 + Polynomial.aeval α (Polynomial.derivative 1) * c = 0
    rw [Polynomial.derivative_one, map_zero, zero_mul, add_zero, h1, heval_mon,
      Derivation.map_one_eq_zero, map_zero, zero_mul]
  have hδ_mul : ∀ f g, δ (f * g) = Polynomial.aeval α f * δ g + Polynomial.aeval α g * δ f :=
    fun f g => by
      simp only [δ, heval_mul, Polynomial.derivative_mul, map_add, map_mul]
      ring
  have hδP : δ P = 0 := by
    change evalCoeffs P + Polynomial.aeval α (Polynomial.derivative P) *
      (- evalCoeffs P / Polynomial.aeval α (Polynomial.derivative P)) = 0
    rw [mul_div_cancel₀ _ hP_deriv_ne]
    ring
  let φ : Polynomial F →ₐ[k] K := (Polynomial.aeval (R := F) α).restrictScalars k
  have hφ_surj : Function.Surjective φ := by
    intro y
    have hy : y ∈ IntermediateField.adjoin F ({α} : Set K) := hα.symm ▸ IntermediateField.mem_top
    have hsub : (IntermediateField.adjoin F ({α} : Set K)).toSubalgebra =
        Algebra.adjoin F ({α} : Set K) :=
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα_int.isAlgebraic
    have hmem : y ∈ Algebra.adjoin F ({α} : Set K) := hsub ▸ hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    exact hmem
  have hker : ∀ f : Polynomial F, φ f = 0 → δ f = 0 := by
    intro f hf
    obtain ⟨q, rfl⟩ := minpoly.dvd F α hf
    rw [hδ_mul, minpoly.aeval F α, hδP, zero_mul, mul_zero, add_zero]
  have hinv : ∀ f₁ f₂ : Polynomial F, φ f₁ = φ f₂ → δ f₁ = δ f₂ := by
    intro f₁ f₂ heq
    have hsub : φ (f₁ - f₂) = 0 := by rw [map_sub, heq, sub_self]
    exact sub_eq_zero.mp (by rw [← hδ_sub]; exact hker _ hsub)
  choose pre hpre using hφ_surj
  let D : Derivation k K K :=
    { toFun := fun y => δ (pre y)
      map_add' := fun y₁ y₂ => by
        have heq : φ (pre (y₁ + y₂)) = φ (pre y₁ + pre y₂) := by rw [map_add, hpre, hpre, hpre]
        rw [hinv _ _ heq, hδ_add]
      map_smul' := fun r y => by
        have heq : φ (pre (r • y)) = φ (r • pre y) := by rw [map_smul, hpre, hpre]
        rw [hinv _ _ heq, hδ_smul]
        rfl
      map_one_eq_zero' := by
        show δ (pre 1) = 0
        have heq : φ (pre 1) = φ 1 := by rw [map_one, hpre]
        rw [hinv _ _ heq, hδ_one]
      leibniz' := fun y₁ y₂ => by
        have heq : φ (pre (y₁ * y₂)) = φ (pre y₁ * pre y₂) := by rw [map_mul, hpre, hpre, hpre]
        show δ (pre (y₁ * y₂)) = y₁ • δ (pre y₂) + y₂ • δ (pre y₁)
        rw [hinv _ _ heq, hδ_mul]
        have hp1 : Polynomial.aeval α (pre y₁) = y₁ := hpre y₁
        have hp2 : Polynomial.aeval α (pre y₂) = y₂ := hpre y₂
        rw [hp1, hp2, smul_eq_mul, smul_eq_mul] }
  refine ⟨D, fun x => ?_⟩
  have hCx : φ (Polynomial.C x) = algebraMap F K x := Polynomial.aeval_C α x
  have heq : φ (pre (algebraMap F K x)) = φ (Polynomial.C x) := by rw [hpre, hCx]
  change δ (pre (algebraMap F K x)) = algebraMap F K (d x)
  rw [hinv _ _ heq]
  simp only [δ, Polynomial.derivative_C, map_zero, zero_mul, add_zero]
  have hCmon : Polynomial.C x = Polynomial.monomial 0 x := rfl
  rw [hCmon, heval_mon, pow_zero, mul_one]

/-- Coefficientwise derivation on `MvPolynomial (Fin e) L` induced by `D : Derivation k L L`. -/
def mvPolynomialCoeffDerivation {k L : Type*} [CommRing k] [CommRing L] [Algebra k L] {e : ℕ}
    (D : Derivation k L L) :
    Derivation k (MvPolynomial (Fin e) L) (MvPolynomial (Fin e) L) := by
  let toFun : MvPolynomial (Fin e) L → MvPolynomial (Fin e) L := fun f =>
    ∑ d ∈ f.support, MvPolynomial.monomial d (D (f.coeff d))
  have hcoeff : ∀ (f : MvPolynomial (Fin e) L) (d : Fin e →₀ ℕ),
      (toFun f).coeff d = D (f.coeff d) := by
    intro f d
    simp only [toFun, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hd : d ∈ f.support
    · rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd hd h
    · rw [MvPolynomial.notMem_support_iff.mp hd, map_zero]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbd : b ≠ d := fun h => hd (h ▸ hb)
      simp [hbd.symm]
  refine
    { toFun := toFun
      map_add' := fun f g => by
        ext d
        change (toFun (f + g)).coeff d = (toFun f + toFun g).coeff d
        rw [hcoeff, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add]
        simp only [add_apply, hcoeff, map_add]
      map_smul' := fun r f => by
        ext d
        change (toFun (r • f)).coeff d = (r • toFun f).coeff d
        rw [hcoeff, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul]
        simp only [smul_apply, hcoeff, D.map_smul]
      map_one_eq_zero' := by
        ext d
        change (toFun 1).coeff d = (0 : MvPolynomial (Fin e) L).coeff d
        rw [hcoeff, AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_one]
        split_ifs <;> simp
      leibniz' := fun f g => by
        show toFun (f * g) = f • toFun g + g • toFun f
        rw [smul_eq_mul, smul_eq_mul]
        ext d
        rw [hcoeff, AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_mul,
          MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
        simp_rw [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun p _ => ?_
          rw [hcoeff]
        · refine Finset.sum_bij (fun p _ => (p.2, p.1))
            (fun p hp => Finset.mem_antidiagonal.mpr (by rw [add_comm]; exact Finset.mem_antidiagonal.mp hp))
            (fun p₁ _ p₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
            (fun p hp => ⟨(p.2, p.1), Finset.mem_antidiagonal.mpr (by rw [add_comm]; exact Finset.mem_antidiagonal.mp hp), rfl⟩)
            (fun p _ => by rw [hcoeff, mul_comm]) }

@[simp]
lemma mvPolynomialCoeffDerivation_coeff {k L : Type*} [CommRing k] [CommRing L] [Algebra k L]
    {e : ℕ} (D : Derivation k L L) (f : MvPolynomial (Fin e) L) (d : Fin e →₀ ℕ) :
    (mvPolynomialCoeffDerivation D f).coeff d = D (f.coeff d) := by
  change (∑ b ∈ f.support, MvPolynomial.monomial b (D (f.coeff b))).coeff d = D (f.coeff d)
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hd : d ∈ f.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd hd h
  · rw [MvPolynomial.notMem_support_iff.mp hd, map_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbd : b ≠ d := fun h => hd (h ▸ hb)
    simp [hbd.symm]

@[simp]
lemma mvPolynomialCoeffDerivation_C {k L : Type*} [CommRing k] [CommRing L] [Algebra k L]
    {e : ℕ} (D : Derivation k L L) (a : L) :
    mvPolynomialCoeffDerivation (e := e) D (MvPolynomial.C a) = MvPolynomial.C (D a) := by
  ext d
  rw [mvPolynomialCoeffDerivation_coeff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp

@[simp]
lemma mvPolynomialCoeffDerivation_X {k L : Type*} [CommRing k] [CommRing L] [Algebra k L]
    {e : ℕ} (D : Derivation k L L) (i : Fin e) :
    mvPolynomialCoeffDerivation D (MvPolynomial.X i) = 0 := by
  ext d
  rw [mvPolynomialCoeffDerivation_coeff, AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_X]
  split_ifs <;> simp

/-- Coefficientwise derivation kills every polynomial whose coefficients lie in `L^p`
(when `CharP L p`). -/
lemma mvPolynomialCoeffDerivation_map_frobenius {k L : Type*} [Field k] [Field L] [Algebra k L]
    (p : ℕ) [Fact p.Prime] [CharP L p] {e : ℕ}
    (D : Derivation k L L) (f : MvPolynomial (Fin e) L) :
    mvPolynomialCoeffDerivation D (MvPolynomial.map (frobenius L p) f) = 0 := by
  ext d
  rw [mvPolynomialCoeffDerivation_coeff, MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero,
    zero_apply, frobenius_def, Derivation.leibniz_pow, nsmul_eq_mul,
    CharP.cast_eq_zero L p, zero_mul]

/-- **Full-rank Jacobian derivations on the function field of an affine variety over a perfect field:**
For a perfect field `k`, `N : ℕ`, and prime `p_Z : Ideal (MvPolynomial (Fin N) k)`, letting
`A = k[T_1,…,T_N] ⧸ p_Z`, `K = FractionRing A`, `t i = algebraMap A K (mk p_Z (X i))`, and
`m = N - p_Z.height.toNat`, there exist `m` derivations `D : Fin m → Derivation k K K` whose
Jacobian rows `(D j (t i))_i` are `K`-linearly independent. -/
theorem exists_derivations_full_rank_of_prime (k : Type*) [Field k] [PerfectField k] (N : ℕ)
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime] :
    let A := MvPolynomial (Fin N) k ⧸ p_Z
    let K := FractionRing A
    let t : Fin N → K := fun i => algebraMap A K (Ideal.Quotient.mk p_Z (MvPolynomial.X i))
    let m : ℕ := N - p_Z.height.toNat
    ∃ D : Fin m → Derivation k K K,
      LinearIndependent K (fun j : Fin m => fun i : Fin N => D j (t i)) := by
  classical
  intro A K t m
  have hA_dom : IsDomain A := Ideal.Quotient.isDomain p_Z
  have hA_ft : Algebra.FiniteType k A :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k p_Z) (Ideal.Quotient.mk_surjective)
  have hK_eft : Algebra.EssFiniteType k K := by
    rw [← RingHom.essFiniteType_algebraMap, IsScalarTower.algebraMap_eq k A K]
    exact RingHom.EssFiniteType.comp
      (RingHom.essFiniteType_algebraMap.mpr inferInstance)
      (RingHom.essFiniteType_algebraMap.mpr inferInstance)
  obtain ⟨s, hs_tb, hs_sep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  have hs_card : s.card = m := by
    have h1 := hs_tb.cardinalMk_eq_trdeg
    have h2 := trdeg_fractionRing_mvPolynomial_quotient k N p_Z
    rw [h2] at h1
    simp only [Cardinal.mk_coe_finset] at h1
    exact Nat.cast_injective h1
  let F := IntermediateField.adjoin k (s : Set K)
  have hK_alg_F : Algebra.IsAlgebraic F K := by
    have h1 : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range ((↑) : s → K))) K := hs_tb.isAlgebraic
    refine ⟨fun z => ?_⟩
    obtain ⟨q, hq_ne, hq_eval⟩ := h1.isAlgebraic z
    have hsub : Algebra.adjoin k (Set.range ((↑) : s → K)) ≤ F.toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨x, rfl⟩
      exact IntermediateField.subset_adjoin k (s : Set K) x.2
    let ι : Algebra.adjoin k (Set.range ((↑) : s → K)) →+* F :=
      { toFun := fun a => ⟨a.1, hsub a.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hι_inj : Function.Injective ι := fun a b h =>
      Subtype.ext (show (a : K) = (b : K) from congrArg (fun x : F => (x : K)) h)
    refine ⟨q.map ι, (Polynomial.map_ne_zero_iff hι_inj).mpr hq_ne, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hq_eval
  have hF_adjoin_t : IntermediateField.adjoin F (Set.range t) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hmemA : ∀ u : A, algebraMap A K u ∈ IntermediateField.adjoin F (Set.range t) := by
      intro u
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
      induction f using MvPolynomial.induction_on with
      | C c =>
        have : algebraMap A K (Ideal.Quotient.mk p_Z (MvPolynomial.C c)) = algebraMap k K c := rfl
        rw [this]
        exact (IntermediateField.adjoin F (Set.range t)).algebraMap_mem (algebraMap k F c)
      | add p q hp hq =>
        rw [map_add, map_add]
        exact (IntermediateField.adjoin F (Set.range t)).add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul, map_mul]
        exact (IntermediateField.adjoin F (Set.range t)).mul_mem hp
          (IntermediateField.subset_adjoin F (Set.range t) ⟨i, rfl⟩)
    exact (IntermediateField.adjoin F (Set.range t)).div_mem (hmemA a) (hmemA b)
  have hK_fd : FiniteDimensional F K := by
    have : Finite (Set.range t) := Set.finite_range t
    have hfd_adj : FiniteDimensional F (IntermediateField.adjoin F (Set.range t)) :=
      IntermediateField.finiteDimensional_adjoin
        (fun x _ => (hK_alg_F.isAlgebraic x).isIntegral)
    exact Module.Finite.equiv ((IntermediateField.equivOfEq hF_adjoin_t).trans
      IntermediateField.topEquiv).toLinearEquiv
  let ιPoly : MvPolynomial s k →ₐ[k] F :=
    MvPolynomial.aeval (fun x : s => (⟨x.1, IntermediateField.subset_adjoin k (s : Set K) x.2⟩ : F))
  have hι_inj : Function.Injective ιPoly := by
    have hcomp : (F.val).comp ιPoly = MvPolynomial.aeval ((↑) : s → K) := by
      ext x; simp [ιPoly]
    have hind : Function.Injective (MvPolynomial.aeval (R := k) ((↑) : s → K)) :=
      algebraicIndependent_iff_injective_aeval.mp hs_tb.1
    intro a b hab
    exact hind (by
      rw [← AlgHom.congr_fun hcomp a, ← AlgHom.congr_fun hcomp b]
      simp [hab])
  let ιFrac : FractionRing (MvPolynomial s k) →ₐ[k] F :=
    IsFractionRing.liftAlgHom hι_inj
  have hιFrac_bij : Function.Bijective ιFrac := by
    refine ⟨ιFrac.injective, ?_⟩
    intro y
    let R_sub : IntermediateField k F := ιFrac.fieldRange
    have htop : R_sub = ⊤ := by
      let T : IntermediateField k K :=
        { carrier := F.val '' (R_sub : Set F)
          mul_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, R_sub.mul_mem ha hb, map_mul _ _ _⟩
          one_mem' := ⟨1, R_sub.one_mem, map_one _⟩
          add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, R_sub.add_mem ha hb, map_add _ _ _⟩
          zero_mem' := ⟨0, R_sub.zero_mem, map_zero _⟩
          inv_mem' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨a⁻¹, R_sub.inv_mem ha, map_inv₀ _ _⟩
          algebraMap_mem' := fun r => ⟨algebraMap k F r, R_sub.algebraMap_mem r, rfl⟩ }
      have hFT : F ≤ T := by
        rw [IntermediateField.adjoin_le_iff]
        rintro x hx
        refine ⟨⟨x, IntermediateField.subset_adjoin k (s : Set K) hx⟩, ?_, rfl⟩
        exact ⟨algebraMap (MvPolynomial s k) (FractionRing (MvPolynomial s k))
          (MvPolynomial.X ⟨x, hx⟩), by simp [ιFrac, ιPoly]⟩
      rw [eq_top_iff]
      intro z _
      obtain ⟨w, hw, hwz⟩ := hFT z.2
      have : w = z := Subtype.ext hwz
      exact this ▸ hw
    have hyR : y ∈ R_sub := htop.symm ▸ IntermediateField.mem_top
    exact hyR
  let eF : FractionRing (MvPolynomial s k) ≃ₐ[k] F := AlgEquiv.ofBijective ιFrac hιFrac_bij
  have hexD : ∀ x : s, ∃ Dx : Derivation k K K,
      ∀ y : s, Dx (y : K) = if y = x then 1 else 0 := by
    intro x
    let dPoly : Derivation k (MvPolynomial s k) (MvPolynomial s k) := MvPolynomial.pderiv x
    let dFrac : Derivation k (FractionRing (MvPolynomial s k)) (FractionRing (MvPolynomial s k)) :=
      derivationLocalization (nonZeroDivisors (MvPolynomial s k)) dPoly
    let dF : Derivation k F F := derivationEquiv eF dFrac
    obtain ⟨DK, hDK⟩ := exists_derivation_lift_of_isSeparable (k := k) (F := F) (K := K) dF
    refine ⟨DK, fun y => ?_⟩
    have hyF : (y : K) = algebraMap F K ⟨y.1, IntermediateField.subset_adjoin k (s : Set K) y.2⟩ := rfl
    rw [hyF, hDK]
    have hy_eF : (⟨y.1, IntermediateField.subset_adjoin k (s : Set K) y.2⟩ : F) =
        eF (algebraMap (MvPolynomial s k) (FractionRing (MvPolynomial s k)) (MvPolynomial.X y)) := by
      simp [eF, ιFrac, ιPoly]
    rw [hy_eF, derivationEquiv_apply, derivationLocalization_algebraMap]
    change algebraMap F K (eF (algebraMap (MvPolynomial s k) _ (MvPolynomial.pderiv x (MvPolynomial.X y)))) = _
    rw [MvPolynomial.pderiv_X]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [hyx]
  choose D_s hD_s using hexD
  let eIdx : Fin m ≃ s := (Fintype.equivFinOfCardEq (by simp [hs_card])).symm
  refine ⟨fun j => D_s (eIdx j), ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let Δ : Derivation k K K := ∑ j : Fin m, c j • D_s (eIdx j)
  have hΔ_apply : ∀ z : K, Δ z = ∑ j : Fin m, c j * D_s (eIdx j) z := by
    intro z
    have hsum_fn : ∀ (T : Finset (Fin m)),
        (∑ j ∈ T, c j • D_s (eIdx j)) z = ∑ j ∈ T, c j * D_s (eIdx j) z := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
        rfl
    exact hsum_fn Finset.univ
  have hΔ_t : ∀ i : Fin N, Δ (t i) = 0 := by
    intro i
    have hci := congrFun hc i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci
    rw [hΔ_apply]
    exact hci
  have hΔ_A : ∀ a : A, Δ (algebraMap A K a) = 0 := by
    intro a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction f using MvPolynomial.induction_on with
    | C r =>
      have : algebraMap A K (Ideal.Quotient.mk p_Z (MvPolynomial.C r)) = algebraMap k K r := rfl
      rw [this, Derivation.map_algebraMap]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, map_mul, Derivation.leibniz, hp, hΔ_t i]
      simp
  have hΔ_all : ∀ z : K, Δ z = 0 := by
    intro z
    obtain ⟨a, b, hb_nzd, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hb_ne : algebraMap A K b ≠ 0 := by
      intro h0
      have hb0 : b = 0 := IsFractionRing.injective A K (by simpa using h0)
      exact nonZeroDivisors.ne_zero hb_nzd hb0
    have hmul : Δ (algebraMap A K a / algebraMap A K b * algebraMap A K b) = 0 := by
      rw [div_mul_cancel₀ _ hb_ne]
      exact hΔ_A a
    rw [Derivation.leibniz, hΔ_A b, smul_zero, zero_add, smul_eq_mul] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hb_ne
  intro j
  have hj0 := hΔ_all (eIdx j : K)
  rw [hΔ_apply] at hj0
  have hsum : ∑ l : Fin m, c l * D_s (eIdx l) (eIdx j : K) = c j := by
    rw [Finset.sum_eq_single j]
    · rw [hD_s (eIdx j) (eIdx j)]
      simp
    · intro l _ hlj
      rw [hD_s (eIdx l) (eIdx j)]
      have hne : eIdx j ≠ eIdx l := fun h => hlj (eIdx.injective h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  rwa [hsum] at hj0

end Derivations

end ChernPoly