-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ChernPoly.Defs
public import ChernPoly.PolyDimension
public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic

@[expose] public section
noncomputable section

open MvPolynomial Ideal

namespace ChernPoly

/-! # Universal Frobenius-Root Derivation Height Bound (for Lemma 2.1 `modp:chow`)

Establishes the Frobenius-transported `K[ξ]`-killing derivation height bound:
1. Flat base change of ideal height under any field homomorphism `φ : k →+* K`.
2. Subspace restriction height bound (`ht(F|_V) + codim(V) ≥ ht(F)`).
3. Core derivation ideal height bound (`ht(H_1|_V, …, H_m|_V) ≥ r - c - s`).
-/

/-! ## Section 1: Flat base change of ideals and heights under field homomorphisms -/

section FieldBaseChange

/-- A field homomorphism `φ : k →+* K` makes `MvPolynomial (Fin h) K` a free
`MvPolynomial (Fin h) k`-module (with basis given by a `k`-basis of `K`). -/
lemma mvPolynomial_moduleFree_of_ringHom {k K : Type*} [Field k] [Field K]
    (φ : k →+* K) (h : ℕ) :
    letI : Algebra k K := φ.toAlgebra
    letI : Algebra (MvPolynomial (Fin h) k) (MvPolynomial (Fin h) K) :=
      (MvPolynomial.map φ).toAlgebra
    Module.Free (MvPolynomial (Fin h) k) (MvPolynomial (Fin h) K) := by
  classical
  let : Algebra k K := φ.toAlgebra
  let : Algebra (MvPolynomial (Fin h) k) (MvPolynomial (Fin h) K) :=
    (MvPolynomial.map φ).toAlgebra
  let B := Module.Basis.ofVectorSpace k K
  let ι := Module.Basis.ofVectorSpaceIndex k K
  have hsmul : ∀ (p : MvPolynomial (Fin h) k) (q : MvPolynomial (Fin h) K),
      p • q = MvPolynomial.map φ p * q := fun _ _ => rfl
  let coord : MvPolynomial (Fin h) K → ι → MvPolynomial (Fin h) k := fun f i =>
    ∑ d ∈ f.support, MvPolynomial.monomial d (B.repr (f.coeff d) i)
  have hcoord_coeff : ∀ f i d, (coord f i).coeff d = B.repr (f.coeff d) i := by
    intro f i d
    simp only [coord, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hd : d ∈ f.support
    · rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hbd; simp [hbd.symm]
      · intro h; exact absurd hd h
    · rw [MvPolynomial.notMem_support_iff.mp hd, map_zero, zero_apply]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbd : b ≠ d := fun h => hd (h ▸ hb)
      simp [hbd.symm]
  let reprFun : MvPolynomial (Fin h) K →ₗ[MvPolynomial (Fin h) k]
      (ι →₀ MvPolynomial (Fin h) k) :=
    { toFun := fun f =>
        Finsupp.onFinset (f.support.biUnion (fun d => (B.repr (f.coeff d)).support))
          (coord f) (fun i hi => by
            by_contra hnot
            apply hi
            ext d
            rw [hcoord_coeff, AddMonoidAlgebra.coeff_zero, zero_apply]
            by_cases hd : d ∈ f.support
            · by_contra hne
              exact hnot (Finset.mem_biUnion.mpr ⟨d, hd, Finsupp.mem_support_iff.mpr hne⟩)
            · rw [MvPolynomial.notMem_support_iff.mp hd, map_zero, zero_apply])
      map_add' := fun f g => by
        ext i d
        simp only [Finsupp.onFinset_apply, hcoord_coeff,
          AddMonoidAlgebra.coeff_add, add_apply, map_add]
      map_smul' := fun p f => by
        ext i d
        simp only [Finsupp.onFinset_apply, RingHom.id_apply, smul_apply, smul_eq_mul,
          hcoord_coeff, hsmul, MvPolynomial.coeff_mul, map_sum]
        rw [show (∑ x ∈ Finset.antidiagonal d,
            B.repr (((MvPolynomial.map φ) p).coeff x.1 * f.coeff x.2)) i =
            ∑ x ∈ Finset.antidiagonal d,
            (B.repr (((MvPolynomial.map φ) p).coeff x.1 * f.coeff x.2)) i from
          map_sum (FunLike.evalAddMonoidHom (ι →₀ k) i) _ _]
        refine Finset.sum_congr rfl fun xy _ => ?_
        rw [MvPolynomial.coeff_map]
        change B.repr (algebraMap k K (p.coeff xy.1) * f.coeff xy.2) i = _
        rw [← Algebra.smul_def, map_smul, smul_apply, smul_eq_mul] }
  let toFun : (ι →₀ MvPolynomial (Fin h) k) →ₗ[MvPolynomial (Fin h) k] MvPolynomial (Fin h) K :=
    Finsupp.linearCombination (MvPolynomial (Fin h) k) (fun i => MvPolynomial.C (B i))
  have hleft : ∀ f, toFun (reprFun f) = f := by
    intro f
    ext d
    simp only [toFun, Finsupp.linearCombination_apply, Finsupp.sum, MvPolynomial.coeff_sum]
    have hterm : ∀ i, ((reprFun f i) • MvPolynomial.C (B i)).coeff d =
        B.repr (f.coeff d) i • B i := by
      intro i
      rw [hsmul, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
      change B i * algebraMap k K ((reprFun f i).coeff d) = _
      rw [mul_comm, ← Algebra.smul_def]
      congr 1
      exact hcoord_coeff f i d
    simp_rw [hterm]
    have hsub : (B.repr (f.coeff d)).support ⊆ (reprFun f).support := by
      intro i hi
      rw [Finsupp.mem_support_iff] at hi ⊢
      intro h0
      apply hi
      have := congrArg (fun p : MvPolynomial (Fin h) k => p.coeff d) h0
      simpa [reprFun, hcoord_coeff] using this
    rw [← Finset.sum_subset hsub]
    · simpa [Finsupp.linearCombination_apply, Finsupp.sum] using B.linearCombination_repr (f.coeff d)
    · intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
  have hright : ∀ g, reprFun (toFun g) = g := by
    intro g
    ext i d
    change (coord (toFun g) i).coeff d = (g i).coeff d
    rw [hcoord_coeff]
    simp only [toFun, Finsupp.linearCombination_apply, Finsupp.sum, MvPolynomial.coeff_sum, map_sum]
    rw [show (∑ x ∈ g.support, B.repr (((g x) • MvPolynomial.C (B x)).coeff d)) i =
        ∑ x ∈ g.support, B.repr (((g x) • MvPolynomial.C (B x)).coeff d) i from
      map_sum (FunLike.evalAddMonoidHom (ι →₀ k) i) _ _]
    have hterm : ∀ j, B.repr (((g j) • MvPolynomial.C (B j)).coeff d) i =
        if j = i then (g j).coeff d else 0 := by
      intro j
      rw [hsmul, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
      change B.repr (B j * algebraMap k K ((g j).coeff d)) i = _
      rw [mul_comm, ← Algebra.smul_def, map_smul, smul_apply, smul_eq_mul,
        B.repr_self, Finsupp.single_apply]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, Ne.symm hji]
    simp_rw [hterm]
    by_cases hi : i ∈ g.support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact absurd hi h
    · rw [Finsupp.notMem_support_iff.mp hi, AddMonoidAlgebra.coeff_zero, zero_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [hji]
  exact Module.Free.of_basis (Module.Basis.ofRepr (LinearEquiv.ofLinearMap reprFun toFun
    (LinearMap.ext hright) (LinearMap.ext hleft)))

/-- Contracting an extended ideal back along `MvPolynomial.map φ` (for any field hom `φ : k →+* K`)
recovers the original ideal. -/
lemma ideal_comap_map_mvPolynomial_of_fieldHom {k K : Type*} [Field k] [Field K]
    (φ : k →+* K) {h : ℕ} (I : Ideal (MvPolynomial (Fin h) k)) :
    (I.map (MvPolynomial.map φ)).comap (MvPolynomial.map φ) = I := by
  classical
  let : Algebra k K := φ.toAlgebra
  refine le_antisymm ?_ Ideal.le_comap_map
  -- Choose a `k`-linear retraction `π : K →ₗ[k] k` with `π 1 = 1`
  have h1ne : (1 : K) ≠ 0 := one_ne_zero
  obtain ⟨π, hπ1⟩ : ∃ π : K →ₗ[k] k, π 1 = 1 := by
    let s : Submodule k K := Submodule.span k {(1 : K)}
    let f0 : s →ₗ[k] k :=
      (LinearEquiv.toSpanNonzeroSingleton k K (1 : K) h1ne).symm.toLinearMap
    obtain ⟨π, hπ⟩ := f0.exists_extend
    refine ⟨π, ?_⟩
    have hmem : (1 : K) ∈ s := Submodule.subset_span (Set.mem_singleton 1)
    have := LinearMap.congr_fun hπ ⟨1, hmem⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype] at this
    rw [this]
    have h1eq : (⟨1, hmem⟩ : s) = LinearEquiv.toSpanNonzeroSingleton k K (1 : K) h1ne 1 := by
      ext; simp
    rw [h1eq]
    exact LinearEquiv.symm_apply_apply _ 1
  -- Apply `π` coefficientwise to polynomials
  let ret : MvPolynomial (Fin h) K → MvPolynomial (Fin h) k := fun f =>
    ∑ d ∈ f.support, MvPolynomial.monomial d (π (f.coeff d))
  have hret_coeff : ∀ f d, (ret f).coeff d = π (f.coeff d) := by
    intro f d
    simp only [ret, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hd : d ∈ f.support
    · rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hbd; simp [hbd.symm]
      · intro h; exact absurd hd h
    · rw [MvPolynomial.notMem_support_iff.mp hd, map_zero]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbd : b ≠ d := fun h => hd (h ▸ hb)
      simp [hbd.symm]
  have hret_add : ∀ f g, ret (f + g) = ret f + ret g := fun f g => by
    ext d; simp [hret_coeff, map_add]
  have hret_map : ∀ p : MvPolynomial (Fin h) k, ret (MvPolynomial.map φ p) = p := fun p => by
    ext d
    rw [hret_coeff, MvPolynomial.coeff_map]
    change π (algebraMap k K (p.coeff d)) = p.coeff d
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hπ1, smul_eq_mul, mul_one]
  have hret_mul_map : ∀ (a : MvPolynomial (Fin h) K) (p : MvPolynomial (Fin h) k),
      ret (a * MvPolynomial.map φ p) = ret a * p := fun a p => by
    ext d
    rw [hret_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [hret_coeff, MvPolynomial.coeff_map]
    change π (a.coeff xy.1 * algebraMap k K (p.coeff xy.2)) = _
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hret_sum : ∀ (s : Finset (MvPolynomial (Fin h) K))
      (g : MvPolynomial (Fin h) K → MvPolynomial (Fin h) K),
      ret (∑ a ∈ s, g a) = ∑ a ∈ s, ret (g a) := by
    intro s g
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      ext d; simp [hret_coeff]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hret_add, ih]
  have hmem : ∀ q ∈ Ideal.span (MvPolynomial.map φ '' (I : Set (MvPolynomial (Fin h) k))),
      ret q ∈ I := by
    intro q hq
    obtain ⟨c, hcsupp, hc⟩ := Submodule.mem_span_set.mp hq
    rw [← hc, Finsupp.sum, hret_sum]
    refine I.sum_mem fun a ha => ?_
    obtain ⟨p, hpI, rfl⟩ := hcsupp ha
    change ret (c (MvPolynomial.map φ p) * MvPolynomial.map φ p) ∈ I
    rw [hret_mul_map]
    exact I.mul_mem_left (ret (c (MvPolynomial.map φ p))) hpI
  intro f hf
  rw [Ideal.mem_comap, Ideal.map] at hf
  have hrf := hmem _ hf
  rwa [hret_map] at hrf

/-- Any field homomorphism `φ : k →+* K` preserves (never decreases) ideal height in
`MvPolynomial (Fin h)`. -/
lemma ideal_height_le_map_fieldHom {k K : Type*} [Field k] [Field K]
    (φ : k →+* K) {h : ℕ} (I : Ideal (MvPolynomial (Fin h) k)) :
    I.height ≤ (I.map (MvPolynomial.map φ)).height := by
  classical
  let : Algebra k K := φ.toAlgebra
  let : Algebra (MvPolynomial (Fin h) k) (MvPolynomial (Fin h) K) :=
    (MvPolynomial.map φ).toAlgebra
  have : Module.Free (MvPolynomial (Fin h) k) (MvPolynomial (Fin h) K) :=
    mvPolynomial_moduleFree_of_ringHom φ h
  have : Module.Flat (MvPolynomial (Fin h) k) (MvPolynomial (Fin h) K) :=
    Module.Flat.of_free
  have : Algebra.HasGoingDown (MvPolynomial (Fin h) k) (MvPolynomial (Fin h) K) :=
    Algebra.HasGoingDown.of_flat
  by_cases htop : I.map (MvPolynomial.map φ) = ⊤
  · rw [htop, Ideal.height_top]; exact le_top
  obtain ⟨q, hq_min, hq_ht⟩ := exists_minimalPrime_height_eq (I.map (MvPolynomial.map φ)) htop
  have : q.IsPrime := hq_min.1.1
  let p := q.comap (MvPolynomial.map φ)
  have : p.IsPrime := Ideal.IsPrime.comap (MvPolynomial.map φ)
  have hIp : I ≤ p := Ideal.le_comap_of_map_le hq_min.1.2
  have hp_le_q : p.height ≤ q.height :=
    height_under_le_of_hasGoingDown (R := MvPolynomial (Fin h) k)
      (S := MvPolynomial (Fin h) K) q
  calc
    I.height ≤ p.height := Ideal.height_mono hIp
    _ ≤ q.height := hp_le_q
    _ = (I.map (MvPolynomial.map φ)).height := hq_ht

lemma ideal_map_fieldHom_ne_top {k K : Type*} [Field k] [Field K]
    (φ : k →+* K) {h : ℕ} {I : Ideal (MvPolynomial (Fin h) k)} (hI : I ≠ ⊤) :
    I.map (MvPolynomial.map φ) ≠ ⊤ := by
  intro htop
  apply hI
  rw [← ideal_comap_map_mvPolynomial_of_fieldHom φ I, htop, Ideal.comap_top]

end FieldBaseChange

/-! ## Section 2: Subspace restriction preserves homogeneity and drops height by at most `codim V` -/

section SubspaceRestriction

/-- The `K`-algebra homomorphism restricting `K[u_1,…,u_h]` to `V ⊆ K^h` in coordinates `b`. -/
def restrictAlgHom {K : Type*} [Field K] {h e : ℕ}
    (V : Submodule K (Fin h → K)) (b : Module.Basis (Fin e) K V) :
    MvPolynomial (Fin h) K →ₐ[K] MvPolynomial (Fin e) K :=
  MvPolynomial.aeval
    (fun j : Fin h => ∑ l : Fin e, MvPolynomial.C ((b l : Fin h → K) j) * MvPolynomial.X l)

lemma restrictFormToSubspace_eq {k K : Type*} [CommRing k] [Field K] [Algebra k K]
    {h e : ℕ} (V : Submodule K (Fin h → K)) (b : Module.Basis (Fin e) K V)
    (f : MvPolynomial (Fin h) k) :
    restrictFormToSubspace V b f = restrictAlgHom V b (MvPolynomial.map (algebraMap k K) f) :=
  rfl

lemma restrictAlgHom_isHomogeneous {K : Type*} [Field K] {h e : ℕ}
    (V : Submodule K (Fin h → K)) (b : Module.Basis (Fin e) K V)
    {f : MvPolynomial (Fin h) K} {d : ℕ} (hf : f.IsHomogeneous d) :
    (restrictAlgHom V b f).IsHomogeneous d := by
  have hlin : ∀ j : Fin h,
      (∑ l : Fin e, MvPolynomial.C ((b l : Fin h → K) j) * MvPolynomial.X l).IsHomogeneous 1 := by
    intro j
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun l _ => ?_
    simpa using (MvPolynomial.isHomogeneous_C (Fin e) ((b l : Fin h → K) j)).mul
      (MvPolynomial.isHomogeneous_X K l)
  -- Express `f` as a sum of monomials of degree `d`
  rw [f.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hm_deg : ∑ j ∈ m.support, m j = d := by
    have h1 := hf (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h1
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
    Finsupp.prod, map_prod]
  have hprod : (∏ j ∈ m.support,
      (restrictAlgHom V b (MvPolynomial.X j)) ^ (m j)).IsHomogeneous (∑ j ∈ m.support, m j) := by
    induction m.support using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact MvPolynomial.isHomogeneous_one (Fin e) K
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha1 : ((restrictAlgHom V b (MvPolynomial.X a)) ^ (m a)).IsHomogeneous (m a) := by
        simpa [restrictAlgHom] using (hlin a).pow (m a)
      exact ha1.mul ih
  rw [hm_deg] at hprod
  have hC : (algebraMap K (MvPolynomial (Fin e) K) (f.coeff m)).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin e) (f.coeff m)
  simpa using hC.mul hprod

lemma restrictFormToSubspace_isHomogeneous {k K : Type*} [CommRing k] [Field K] [Algebra k K]
    {h e : ℕ} (V : Submodule K (Fin h → K)) (b : Module.Basis (Fin e) K V)
    {f : MvPolynomial (Fin h) k} {d : ℕ} (hf : f.IsHomogeneous d) :
    (restrictFormToSubspace V b f).IsHomogeneous d :=
  restrictAlgHom_isHomogeneous V b (hf.map (algebraMap k K))

/-- Linear change of variables on `MvPolynomial (Fin h) K` from an invertible matrix. -/
private def linearChangeEquiv {K : Type*} [Field K] {h : ℕ}
    (M : Matrix (Fin h) (Fin h) K) (hM : IsUnit M.det) :
    MvPolynomial (Fin h) K ≃ₐ[K] MvPolynomial (Fin h) K := by
  let M_inv : Matrix (Fin h) (Fin h) K := M⁻¹
  have hM_mul : M * M_inv = 1 := Matrix.mul_nonsing_inv M hM
  have hM_inv_mul : M_inv * M = 1 := Matrix.nonsing_inv_mul M hM
  let φ : MvPolynomial (Fin h) K →ₐ[K] MvPolynomial (Fin h) K :=
    MvPolynomial.aeval (fun j => ∑ l : Fin h, MvPolynomial.C (M j l) * MvPolynomial.X l)
  let ψ : MvPolynomial (Fin h) K →ₐ[K] MvPolynomial (Fin h) K :=
    MvPolynomial.aeval (fun j => ∑ l : Fin h, MvPolynomial.C (M_inv j l) * MvPolynomial.X l)
  refine AlgEquiv.ofAlgHom φ ψ ?_ ?_
  · refine MvPolynomial.algHom_ext fun j => ?_
    change φ (ψ (MvPolynomial.X j)) = MvPolynomial.X j
    simp only [φ, ψ, MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.aeval_C,
      ← MvPolynomial.C_eq_algebraMap, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum : ∀ t : Fin h,
        ∑ l : Fin h, MvPolynomial.C (M_inv j l) * (MvPolynomial.C (M l t) * MvPolynomial.X t) =
          MvPolynomial.C ((M_inv * M) j t) * MvPolynomial.X t := by
      intro t
      simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
      rfl
    simp_rw [hsum, hM_inv_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro t _ htj; simp [htj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  · refine MvPolynomial.algHom_ext fun j => ?_
    change ψ (φ (MvPolynomial.X j)) = MvPolynomial.X j
    simp only [φ, ψ, MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.aeval_C,
      ← MvPolynomial.C_eq_algebraMap, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum : ∀ t : Fin h,
        ∑ l : Fin h, MvPolynomial.C (M j l) * (MvPolynomial.C (M_inv l t) * MvPolynomial.X t) =
          MvPolynomial.C ((M * M_inv) j t) * MvPolynomial.X t := by
      intro t
      simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
      rfl
    simp_rw [hsum, hM_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro t _ htj; simp [htj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h

private lemma ideal_height_le_map_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (f : A ≃+* B) (J : Ideal A) :
    J.height ≤ (J.map (f : A →+* B)).height := by
  by_cases htop : J.map (f : A →+* B) = ⊤
  · rw [htop, Ideal.height_top]; exact le_top
  obtain ⟨q, hq_min, hq_ht⟩ := exists_minimalPrime_height_eq (J.map (f : A →+* B)) htop
  have : q.IsPrime := hq_min.1.1
  let p := q.comap (f : A →+* B)
  have : p.IsPrime := Ideal.IsPrime.comap (f : A →+* B)
  have hJp : J ≤ p := Ideal.le_comap_of_map_le hq_min.1.2
  rw [← hq_ht]
  refine (Ideal.height_mono hJp).trans ?_
  rw [PrimeSpectrum.height_eq_orderHeight ⟨p, inferInstance⟩,
    PrimeSpectrum.height_eq_orderHeight ⟨q, inferInstance⟩,
    Order.height_eq_iSup_last_eq, Order.height_eq_iSup_last_eq]
  refine iSup_le fun s => iSup_le fun hs => ?_
  let s' : LTSeries (PrimeSpectrum B) :=
    { length := s.length
      toFun := fun i => ⟨(s i).asIdeal.map (f : A →+* B),
        Ideal.map_isPrime_of_equiv f⟩
      step := fun i => by
        have hlt : (s i.castSucc).asIdeal < (s i.succ).asIdeal := s.step i
        change (s i.castSucc).asIdeal.map (f : A →+* B) < (s i.succ).asIdeal.map (f : A →+* B)
        refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq => hlt.ne ?_
        have h1 := congrArg (Ideal.comap (f : A →+* B)) heq
        rwa [Ideal.comap_map_of_bijective _ f.bijective,
          Ideal.comap_map_of_bijective _ f.bijective] at h1 }
  have hs'_last : s'.last = ⟨q, inferInstance⟩ := by
    ext x
    change x ∈ (s.last).asIdeal.map (f : A →+* B) ↔ x ∈ q
    rw [hs]
    change x ∈ p.map (f : A →+* B) ↔ x ∈ q
    rw [Ideal.map_comap_of_surjective _ f.surjective]
  exact le_iSup_of_le s' (le_iSup_of_le hs'_last le_rfl)

/-- A ring equivalence preserves ideal height. -/
lemma ideal_height_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) :
    (I.map (e : R →+* S)).height = I.height := by
  refine le_antisymm ?_ (ideal_height_le_map_ringEquiv e I)
  have hback : (I.map (e : R →+* S)).map (e.symm : S →+* R) = I := by
    rw [Ideal.map_map]
    have : (e.symm : S →+* R).comp (e : R →+* S) = RingHom.id R := by ext x; simp
    rw [this, Ideal.map_id]
  have h2 := ideal_height_le_map_ringEquiv e.symm (I.map (e : R →+* S))
  rwa [hback] at h2

/-- Restricting a homogeneous ideal of `K[u_1,…,u_h]` to a `K`-linear subspace `V ⊆ K^h` of
dimension `e` (codimension `s = h - e`) drops height by at most `s`. -/
theorem height_le_map_restrictAlgHom_add_codim {K : Type*} [Field K] {h e s : ℕ}
    (hes : e + s = h)
    (V : Submodule K (Fin h → K)) (b : Module.Basis (Fin e) K V)
    (I : Ideal (MvPolynomial (Fin h) K)) :
    I.height ≤ (I.map (restrictAlgHom V b : MvPolynomial (Fin h) K →+* MvPolynomial (Fin e) K)).height + s := by
  classical
  -- Extend `b` to a basis of `Fin h → K`
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl V
  have hW_dim : Module.finrank K W = s := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hW
    have hV_dim : Module.finrank K V = e := by simpa using Module.finrank_eq_card_basis b
    have htop_dim : Module.finrank K (Fin h → K) = h := Module.finrank_fin_fun K
    omega
  let bW : Module.Basis (Fin s) K W :=
    (Module.finBasis K W).reindex (finCongr hW_dim)
  let eqFin : Fin e ⊕ Fin s ≃ Fin h := finSumFinEquiv.trans (finCongr hes)
  let bSum : Module.Basis (Fin e ⊕ Fin s) K (Fin h → K) :=
    (b.prod bW).map (Submodule.prodEquivOfIsCompl V W hW)
  let B : Module.Basis (Fin h) K (Fin h → K) := bSum.reindex eqFin
  have hB_left : ∀ l : Fin e, B (eqFin (Sum.inl l)) = (b l : Fin h → K) := by
    intro l
    simp only [B, bSum, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
      Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inl, Function.comp_apply,
      Sum.elim_inl]
    change (V.subtype.coprod W.subtype) (b l, 0) = (b l : Fin h → K)
    simp
  -- Define invertible matrix `M j k = (B k) j`
  let M : Matrix (Fin h) (Fin h) K := Matrix.of fun j k => B k j
  have hM_unit : IsUnit M.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    have hM_eq : M = (Pi.basisFun K (Fin h)).toMatrix B := by
      ext j k
      simp [M, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    rw [hM_eq]
    exact isUnit_iff_exists_inv.mpr ⟨B.toMatrix (Pi.basisFun K (Fin h)),
      Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun K (Fin h)) B⟩
  let ψ := linearChangeEquiv M hM_unit
  -- Coordinate projection `proj : K[X_0,…,X_{h-1}] →ₐ[K] K[ξ_0,…,ξ_{e-1}]`
  let proj : MvPolynomial (Fin h) K →ₐ[K] MvPolynomial (Fin e) K :=
    MvPolynomial.aeval (fun k : Fin h =>
      match eqFin.symm k with
      | Sum.inl l => MvPolynomial.X l
      | Sum.inr _ => 0)
  have hcomp : proj.comp ψ.toAlgHom = restrictAlgHom V b := by
    refine MvPolynomial.algHom_ext fun j => ?_
    change proj (ψ (MvPolynomial.X j)) = restrictAlgHom V b (MvPolynomial.X j)
    have hψX : ψ (MvPolynomial.X j) = ∑ l : Fin h, MvPolynomial.C (M j l) * MvPolynomial.X l := by
      simp [ψ, linearChangeEquiv]
    rw [hψX, map_sum]
    simp only [map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes, restrictAlgHom,
      MvPolynomial.aeval_X]
    rw [← eqFin.sum_comp]
    rw [Fintype.sum_sum_type]
    have hright_zero : ∑ r : Fin s,
        algebraMap K (MvPolynomial (Fin e) K) (M j (eqFin (Sum.inr r))) *
          proj (MvPolynomial.X (eqFin (Sum.inr r))) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      simp [proj]
    rw [hright_zero, add_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [proj, MvPolynomial.aeval_X, Equiv.symm_apply_apply, M, Matrix.of_apply,
      hB_left l]
  -- `proj` is surjective with kernel spanned by the `s` variables `X (eqFin (Sum.inr r))`
  have hproj_surj : Function.Surjective proj := by
    intro g
    let incl : MvPolynomial (Fin e) K →ₐ[K] MvPolynomial (Fin h) K :=
      MvPolynomial.aeval (fun l : Fin e => MvPolynomial.X (eqFin (Sum.inl l)))
    refine ⟨incl g, ?_⟩
    have hid : proj.comp incl = AlgHom.id K (MvPolynomial (Fin e) K) := by
      refine MvPolynomial.algHom_ext fun l => ?_
      simp [proj, incl]
    exact AlgHom.congr_fun hid g
  let S_L : Finset (MvPolynomial (Fin h) K) :=
    Finset.univ.image (fun r : Fin s => MvPolynomial.X (eqFin (Sum.inr r)))
  have hSL_card : S_L.card ≤ s := Finset.card_image_le.trans (by simp)
  have hker : RingHom.ker (proj : MvPolynomial (Fin h) K →+* MvPolynomial (Fin e) K) =
      Ideal.span (S_L : Set (MvPolynomial (Fin h) K)) := by
    refine le_antisymm ?_ ?_
    · intro f hf
      rw [RingHom.mem_ker] at hf
      let incl : MvPolynomial (Fin e) K →ₐ[K] MvPolynomial (Fin h) K :=
        MvPolynomial.aeval (fun l : Fin e => MvPolynomial.X (eqFin (Sum.inl l)))
      have hsub : f - incl (proj f) ∈ Ideal.span (S_L : Set (MvPolynomial (Fin h) K)) := by
        clear hf
        induction f using MvPolynomial.induction_on with
        | C c => simp [proj, incl]
        | add p q hp hq =>
          have : p + q - incl (proj (p + q)) = (p - incl (proj p)) + (q - incl (proj q)) := by
            simp only [map_add]; ring
          rw [this]
          exact Ideal.add_mem _ hp hq
        | mul_X p k hp =>
          have : p * MvPolynomial.X k - incl (proj (p * MvPolynomial.X k)) =
              (p - incl (proj p)) * MvPolynomial.X k +
              incl (proj p) * (MvPolynomial.X k - incl (proj (MvPolynomial.X k))) := by
            simp only [map_mul]; ring
          rw [this]
          refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
          cases hk : eqFin.symm k with
          | inl l =>
            have hkeq : k = eqFin (Sum.inl l) := by rw [← hk, Equiv.apply_symm_apply]
            simp [proj, incl, hkeq]
          | inr r =>
            have hkeq : k = eqFin (Sum.inr r) := by rw [← hk, Equiv.apply_symm_apply]
            have hproj0 : proj (MvPolynomial.X k) = 0 := by simp [proj, hk]
            rw [hproj0, map_zero, sub_zero, hkeq]
            exact Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ r)))
      have hpf : proj f = 0 := hf
      rw [hpf, map_zero, sub_zero] at hsub
      exact hsub
    · rw [Ideal.span_le]
      rintro _ hmem
      rw [Finset.mem_coe, Finset.mem_image] at hmem
      obtain ⟨r, _, rfl⟩ := hmem
      change proj (MvPolynomial.X (eqFin (Sum.inr r))) = 0
      simp [proj]
  -- Now chain height preservation under `ψ` and `ideal_height_le_map_quotient_add_card`
  let J := I.map (ψ.toRingEquiv : MvPolynomial (Fin h) K →+* MvPolynomial (Fin h) K)
  have hI_eq_J : I.height = J.height := (ideal_height_map_ringEquiv ψ.toRingEquiv I).symm
  let projR : MvPolynomial (Fin h) K →+* MvPolynomial (Fin e) K := proj.toRingHom
  let qEquiv : (MvPolynomial (Fin h) K ⧸ RingHom.ker projR) ≃+* MvPolynomial (Fin e) K :=
    RingHom.quotientKerEquivOfSurjective (f := projR) hproj_surj
  let eKer : (MvPolynomial (Fin h) K ⧸ Ideal.span (S_L : Set (MvPolynomial (Fin h) K))) ≃+* MvPolynomial (Fin e) K :=
    (Ideal.quotEquivOfEq hker.symm).trans qEquiv
  have hcomp_ring : (eKer : (MvPolynomial (Fin h) K ⧸ Ideal.span (S_L : Set (MvPolynomial (Fin h) K))) →+* MvPolynomial (Fin e) K).comp
      (Ideal.Quotient.mk (Ideal.span (S_L : Set (MvPolynomial (Fin h) K)))) = projR := by
    refine RingHom.ext fun f => ?_
    change qEquiv ((Ideal.quotEquivOfEq hker.symm) (Ideal.Quotient.mk _ f)) = projR f
    rw [Ideal.quotEquivOfEq_mk]
    exact RingHom.quotientKerEquivOfSurjective_apply_mk hproj_surj f
  have hcomp_total : projR.comp (ψ.toRingEquiv : MvPolynomial (Fin h) K →+* MvPolynomial (Fin h) K) =
      (restrictAlgHom V b : MvPolynomial (Fin h) K →+* MvPolynomial (Fin e) K) :=
    RingHom.ext fun f => AlgHom.congr_fun hcomp f
  have hmap2 : (J.map (Ideal.Quotient.mk (Ideal.span (S_L : Set (MvPolynomial (Fin h) K))))).map (eKer : _ →+* _) =
      I.map (restrictAlgHom V b : MvPolynomial (Fin h) K →+* MvPolynomial (Fin e) K) := by
    rw [Ideal.map_map, hcomp_ring, Ideal.map_map, hcomp_total]
  have hmap_eq : (J.map (Ideal.Quotient.mk (Ideal.span (S_L : Set (MvPolynomial (Fin h) K))))).height =
      (I.map (restrictAlgHom V b : MvPolynomial (Fin h) K →+* MvPolynomial (Fin e) K)).height := by
    rw [← hmap2]
    exact (ideal_height_map_ringEquiv eKer _).symm
  by_cases hJtop : J ⊔ Ideal.span (S_L : Set (MvPolynomial (Fin h) K)) = ⊤
  · have hqtop : J.map (Ideal.Quotient.mk (Ideal.span (S_L : Set (MvPolynomial (Fin h) K)))) = ⊤ := by
      rw [Ideal.eq_top_iff_one] at hJtop ⊢
      obtain ⟨a, ha, b', hb', hab⟩ := Submodule.mem_sup.mp hJtop
      have h1 : Ideal.Quotient.mk (Ideal.span (S_L : Set (MvPolynomial (Fin h) K))) a = 1 := by
        have hsum := congrArg (Ideal.Quotient.mk (Ideal.span (S_L : Set (MvPolynomial (Fin h) K)))) hab
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb', add_zero, map_one] at hsum
        exact hsum
      rw [← h1]
      exact Ideal.mem_map_of_mem _ ha
    rw [← hmap_eq, hqtop, Ideal.height_top]
    exact le_top
  · have hJ_le := ideal_height_le_map_quotient_add_card (K := K) J S_L hJtop
    rw [hI_eq_J, ← hmap_eq]
    exact hJ_le.trans (by gcongr)

end SubspaceRestriction

/-! ## Section 3: Core derivation ideal height bound (`ht(H_1|_V, …, H_m|_V) ≥ r - c - s`) -/

section CoreHeightBound

lemma homogeneousComponent_mul_antidiag {K : Type*} [CommSemiring K] {h : ℕ}
    (n : ℕ) (a b : MvPolynomial (Fin h) K) :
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
      have : d.degree = d1 + d2 := by rw [← hp_sum, map_add]
      rw [← this]; exact hd
    rw [Finset.sum_eq_single (d1, d2)]
    · simp [d1, d2]
    · intro k _ hk
      by_cases h1 : d1 = k.1
      · by_cases h2 : d2 = k.2
        · exfalso; exact hk (Prod.ext h1.symm h2.symm)
        · simp [d2, h2]
      · simp [d1, h1]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr hd12) hnot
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

lemma homogeneousComponent_of_isHomogeneous {K : Type*} [CommSemiring K] {h d n : ℕ}
    {f : MvPolynomial (Fin h) K} (hf : f.IsHomogeneous d) :
    MvPolynomial.homogeneousComponent n f = if n = d then f else 0 := by
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent]
  have hw : Finsupp.weight 1 m = m.degree := by
    change (∑ x ∈ m.support, m x * 1) = ∑ i ∈ m.support, m i
    simp
  split_ifs with h1 h2 h2
  · rfl
  · simp only [AddMonoidAlgebra.coeff_zero, zero_apply]
    by_contra hne
    have hm := hf hne
    rw [hw] at hm
    exact h2 (h1.symm.trans hm)
  · subst h2
    by_contra hne
    have hm := hf (Ne.symm hne)
    rw [hw] at hm
    exact h1 hm
  · simp

/-- An ideal generated by homogeneous polynomials is homogeneous. -/
lemma isHomogeneousIdeal_span {K : Type*} [CommRing K] {h : ℕ}
    {S : Set (MvPolynomial (Fin h) K)} (hS : ∀ f ∈ S, ∃ d, f.IsHomogeneous d) :
    IsHomogeneousIdeal (Ideal.span S) := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    intro n
    obtain ⟨d, hd⟩ := hS x hx
    rw [homogeneousComponent_of_isHomogeneous hd]
    split_ifs
    · exact Ideal.subset_span hx
    · exact Ideal.zero_mem _
  | zero => intro n; simp
  | add x y _ _ hx hy =>
    intro n
    rw [map_add]
    exact Ideal.add_mem _ (hx n) (hy n)
  | smul a x _ hx =>
    intro n
    change MvPolynomial.homogeneousComponent n (a * x) ∈ Ideal.span S
    rw [homogeneousComponent_mul_antidiag]
    refine Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hx k.2)

lemma mvPolynomial_map_frobenius_universalPolyP {k : Type*} [Field k] (p N h e : ℕ)
    [Fact p.Prime] [CharP k p]
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k) :
    let K := FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)
    letI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    MvPolynomial.map (frobenius K p) (universalPolyP p N h e p_Z V b F) =
      (universalPolyQ p N h e p_Z V b F) ^ p := by
  intro K
  let : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP (MvPolynomial (Fin e) K) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin e) K) p
  unfold universalPolyP universalPolyQ
  rw [map_sum, sum_pow_char]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, MvPolynomial.map_C, mul_pow, ← MvPolynomial.C_pow, frobenius_def]

lemma universalPolyQ_isHomogeneous {k : Type*} [Field k] (p N h e d₀ : ℕ)
    [Fact p.Prime] [CharP k p]
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k)
    (hF_hom : ∀ i, (F i).IsHomogeneous d₀) :
    (universalPolyQ p N h e p_Z V b F).IsHomogeneous d₀ := by
  let K := FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)
  let : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  unfold universalPolyQ
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  have h1 : (MvPolynomial.map (frobenius K p) (restrictFormToSubspace V b (F i))).IsHomogeneous d₀ :=
    (restrictFormToSubspace_isHomogeneous V b (hF_hom i)).map (frobenius K p)
  simpa using (MvPolynomial.isHomogeneous_C (Fin e) (genericCoord p_Z i)).mul h1

lemma universalPolyP_isHomogeneous {k : Type*} [Field k] (p N h e d₀ : ℕ)
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k)
    (hF_hom : ∀ i, (F i).IsHomogeneous d₀) :
    (universalPolyP p N h e p_Z V b F).IsHomogeneous (p * d₀) := by
  unfold universalPolyP
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  have h1 : ((restrictFormToSubspace V b (F i)) ^ p).IsHomogeneous (p * d₀) := by
    rw [mul_comm]
    exact (restrictFormToSubspace_isHomogeneous V b (hF_hom i)).pow p
  simpa using (MvPolynomial.isHomogeneous_C (Fin e) (genericCoord p_Z i)).mul h1

lemma mvPolynomialCoeffDerivation_universalPolyQ {k : Type*} [Field k] (p N h e : ℕ)
    [Fact p.Prime] [CharP k p]
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k)
    (D : Derivation k (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))) :
    let K := FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)
    letI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    mvPolynomialCoeffDerivation D (universalPolyQ p N h e p_Z V b F) =
      ∑ i : Fin N, MvPolynomial.C (D (genericCoord p_Z i)) *
        MvPolynomial.map (frobenius K p) (restrictFormToSubspace V b (F i)) := by
  intro K
  let : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  unfold universalPolyQ
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, mvPolynomialCoeffDerivation_C,
    mvPolynomialCoeffDerivation_map_frobenius p D, smul_zero, zero_add, smul_eq_mul, mul_comm]

/-- **Core height lower bound for Lemma 2.1 (`modp:chow`):**
There exist `m = N - c` derivations `D : Fin m → Derivation k K K` whose images
`H j = D_j(Q_y|_V)` are homogeneous of degree `d_0` and generate an ideal of height at least
`r - c - s` in `R_0 = K[ξ_1,…,ξ_e]`. -/
theorem exists_derivations_universalPolyQ_height {k : Type*} [Field k] [PerfectField k]
    (p N h e s r d₀ : ℕ) [Fact p.Prime] [CharP k p]
    (hd₀ : 1 ≤ d₀) (hes : e + s = h)
    (p_Z : Ideal (MvPolynomial (Fin N) k)) [p_Z.IsPrime]
    (V : Submodule (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z))
      (Fin h → FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)))
    (b : Module.Basis (Fin e) (FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)) V)
    (F : Fin N → MvPolynomial (Fin h) k)
    (hF_hom : ∀ i, (F i).IsHomogeneous d₀)
    (hF_ht : (r : ℕ∞) ≤ (Ideal.span (Set.range F)).height) :
    let K := FractionRing (MvPolynomial (Fin N) k ⧸ p_Z)
    let m : ℕ := N - p_Z.height.toNat
    ∃ D : Fin m → Derivation k K K,
      ((r - p_Z.height.toNat - s : ℕ) : ℕ∞) ≤
        (Ideal.span (Set.range (fun j : Fin m =>
          mvPolynomialCoeffDerivation (D j) (universalPolyQ p N h e p_Z V b F)))).height := by
  classical
  intro K m
  let : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨D, hD_ind⟩ := exists_derivations_full_rank_of_prime k N p_Z
  refine ⟨D, ?_⟩
  let H : Fin m → MvPolynomial (Fin e) K := fun j =>
    mvPolynomialCoeffDerivation (D j) (universalPolyQ p N h e p_Z V b F)
  let F_tilde : Fin N → MvPolynomial (Fin e) K := fun i => restrictFormToSubspace V b (F i)
  let F_frob : Fin N → MvPolynomial (Fin e) K := fun i => MvPolynomial.map (frobenius K p) (F_tilde i)
  have hH_eq : ∀ j : Fin m, H j = ∑ i : Fin N, MvPolynomial.C (D j (genericCoord p_Z i)) * F_frob i :=
    fun j => mvPolynomialCoeffDerivation_universalPolyQ p N h e p_Z V b F (D j)
  have hFfrob_hom : ∀ i, (F_frob i).IsHomogeneous d₀ := fun i =>
    (restrictFormToSubspace_isHomogeneous V b (hF_hom i)).map (frobenius K p)
  -- `c := p_Z.height.toNat ≤ N`
  have hc_le : p_Z.height.toNat ≤ N := by
    have hlt : p_Z.height ≤ (N : ℕ∞) := by
      have h1 := Ideal.height_le_ringKrullDim_of_ne_top (I := p_Z) (Ideal.IsPrime.ne_top inferInstance)
      rw [mvPolynomial_ringKrullDim k N] at h1
      exact WithBot.coe_le_coe.mp (by simpa using h1)
    exact ENat.toNat_le_of_le_natCast hlt
  let c : ℕ := p_Z.height.toNat
  have hmc : m + c = N := Nat.sub_add_cancel hc_le
  -- Extend the `m` linearly independent Jacobian rows `J_rows` to a spanning set by adding `c` rows `W`
  let J_rows : Fin m → (Fin N → K) := fun j i => D j (genericCoord p_Z i)
  let S_J : Submodule K (Fin N → K) := Submodule.span K (Set.range J_rows)
  obtain ⟨S_W, hSW⟩ := Submodule.exists_isCompl S_J
  have hSW_dim : Module.finrank K S_W = c := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hSW
    have hD_ind' : LinearIndependent K J_rows := hD_ind
    have hJ_dim : Module.finrank K S_J = m := by
      simpa [S_J] using finrank_span_eq_card hD_ind'
    have hN_dim : Module.finrank K (Fin N → K) = N := Module.finrank_fin_fun K
    omega
  let bW : Module.Basis (Fin c) K S_W := (Module.finBasis K S_W).reindex (finCongr hSW_dim)
  let G : Fin c → MvPolynomial (Fin e) K := fun a =>
    ∑ i : Fin N, MvPolynomial.C ((bW a : Fin N → K) i) * F_frob i
  have hG_hom : ∀ a, (G a).IsHomogeneous d₀ := fun a =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
      simpa using (MvPolynomial.isHomogeneous_C (Fin e) ((bW a : Fin N → K) i)).mul (hFfrob_hom i)
  -- Every `F_frob i` lies in `Ideal.span (Set.range H) ⊔ Ideal.span (Set.range G)`
  have hFfrob_mem : ∀ i : Fin N,
      F_frob i ∈ Ideal.span (Set.range H) ⊔ Ideal.span (Set.range G) := by
    intro i
    let e_i : Fin N → K := Pi.single i 1
    have he_mem : e_i ∈ S_J ⊔ S_W := by rw [hSW.sup_eq_top]; trivial
    obtain ⟨vJ, hvJ, vW, hvW, hsum_v⟩ := Submodule.mem_sup.mp he_mem
    obtain ⟨cJ, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (v := J_rows)).mp hvJ
    have hvW_eq : vW = ∑ a : Fin c, (bW.repr ⟨vW, hvW⟩ a) • (bW a : Fin N → K) := by
      have hsr := congrArg (S_W.subtype : S_W →ₗ[K] (Fin N → K)) (bW.sum_repr ⟨vW, hvW⟩)
      rw [map_sum] at hsr
      simpa using hsr.symm
    have hcomb : F_frob i =
        (∑ j ∈ cJ.support, MvPolynomial.C (cJ j) * H j) +
        (∑ a : Fin c, MvPolynomial.C (bW.repr ⟨vW, hvW⟩ a) * G a) := by
      simp_rw [hH_eq, G, Finset.mul_sum, ← mul_assoc, ← map_mul]
      rw [Finset.sum_comm (s := cJ.support), Finset.sum_comm (s := (Finset.univ : Finset (Fin c)))]
      rw [← Finset.sum_add_distrib]
      have hcoord : ∀ l : Fin N,
          ((∑ j ∈ cJ.support, MvPolynomial.C (cJ j * D j (genericCoord p_Z l)) * F_frob l) +
           (∑ a : Fin c, MvPolynomial.C (bW.repr ⟨vW, hvW⟩ a * (bW a : Fin N → K) l) * F_frob l)) =
          MvPolynomial.C (e_i l) * F_frob l := by
        intro l
        simp_rw [← Finset.sum_mul, ← map_sum, ← add_mul, ← map_add]
        congr 2
        have hl := congrFun hsum_v l
        rw [hvW_eq] at hl
        simpa [Finsupp.sum, J_rows, smul_eq_mul] using hl
      simp_rw [hcoord]
      rw [Finset.sum_eq_single i]
      · simp [e_i]
      · intro l _ hli; simp [e_i, hli]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hcomb]
    refine Ideal.add_mem _ ?_ ?_
    · refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ ?_
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩)
    · refine Ideal.sum_mem _ fun a _ => Ideal.mul_mem_left _ _ ?_
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨a, rfl⟩)
  have hspan_le : Ideal.span (Set.range F_frob) ≤
      Ideal.span (Set.range H) ⊔ Ideal.span (Set.range G) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hFfrob_mem i
  -- Chain heights: `r ≤ ht(F) ≤ ht(F_K) ≤ ht(F_tilde) + s ≤ ht(F_frob) + s ≤ ht(H) + c + s`
  have h1 : (r : ℕ∞) ≤ (Ideal.span (Set.range (fun i => MvPolynomial.map (algebraMap k K) (F i)))).height := by
    have hmap : (Ideal.span (Set.range F)).map (MvPolynomial.map (algebraMap k K)) =
        Ideal.span (Set.range (fun i => MvPolynomial.map (algebraMap k K) (F i))) := by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    rw [← hmap]
    exact hF_ht.trans (ideal_height_le_map_fieldHom (algebraMap k K) _)
  have h2 : (Ideal.span (Set.range (fun i => MvPolynomial.map (algebraMap k K) (F i)))).height ≤
      (Ideal.span (Set.range F_tilde)).height + s := by
    have hmap : (Ideal.span (Set.range (fun i => MvPolynomial.map (algebraMap k K) (F i)))).map
        (restrictAlgHom V b : MvPolynomial (Fin h) K →+* MvPolynomial (Fin e) K) =
        Ideal.span (Set.range F_tilde) := by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    rw [← hmap]
    exact height_le_map_restrictAlgHom_add_codim hes V b _
  have h3 : (Ideal.span (Set.range F_tilde)).height ≤ (Ideal.span (Set.range F_frob)).height := by
    have hmap : (Ideal.span (Set.range F_tilde)).map (MvPolynomial.map (frobenius K p)) =
        Ideal.span (Set.range F_frob) := by
      rw [Ideal.map_span, ← Set.range_comp]
      rfl
    rw [← hmap]
    exact ideal_height_le_map_fieldHom (frobenius K p) _
  -- Now bound `ht(span H ⊔ span G) ≤ ht(span H) + c` via `homogeneous_ideal_height_sup_span_le`
  have hH_hom_each : ∀ j : Fin m, (H j).IsHomogeneous d₀ := by
    intro j
    rw [hH_eq j]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
    simpa using (MvPolynomial.isHomogeneous_C (Fin e) (D j (genericCoord p_Z i))).mul (hFfrob_hom i)
  have hH_hom : IsHomogeneousIdeal (Ideal.span (Set.range H)) :=
    isHomogeneousIdeal_span (by rintro _ ⟨j, rfl⟩; exact ⟨d₀, hH_hom_each j⟩)
  have hH_ne_top : Ideal.span (Set.range H) ≠ ⊤ := by
    have hle : Ideal.span (Set.range H) ≤ irrelevantIdeal K e := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, mem_irrelevantIdeal_iff]
      by_contra h0
      have hdeg0 := hH_hom_each j (by rwa [← MvPolynomial.constantCoeff_eq])
      simp at hdeg0
      omega
    exact fun htop => irrelevantIdeal_ne_top e (top_unique (htop ▸ hle))
  let sG : Finset (MvPolynomial (Fin e) K) := Finset.univ.image G
  have hsG_eq : Ideal.span (sG : Set (MvPolynomial (Fin e) K)) = Ideal.span (Set.range G) := by
    simp [sG]
  have hsG_irr : ∀ g ∈ sG, g ∈ irrelevantIdeal K e := by
    intro g hg
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hg
    rw [mem_irrelevantIdeal_iff]
    by_contra h0
    have hdeg0 := hG_hom a (by rwa [← MvPolynomial.constantCoeff_eq])
    simp at hdeg0
    omega
  have h4 : (Ideal.span (Set.range F_frob)).height ≤ (Ideal.span (Set.range H)).height + c := by
    calc
      (Ideal.span (Set.range F_frob)).height
          ≤ (Ideal.span (Set.range H) ⊔ Ideal.span (Set.range G)).height := Ideal.height_mono hspan_le
      _ = (Ideal.span (Set.range H) ⊔ Ideal.span (sG : Set (MvPolynomial (Fin e) K))).height := by
          rw [hsG_eq]
      _ ≤ (Ideal.span (Set.range H)).height + sG.card :=
          homogeneous_ideal_height_sup_span_le (Ideal.span (Set.range H)) hH_hom hH_ne_top sG hsG_irr
      _ ≤ (Ideal.span (Set.range H)).height + c := by
          gcongr
          exact Finset.card_image_le.trans (by simp)
  have hchain : (r : ℕ∞) ≤ (Ideal.span (Set.range H)).height + (c + s : ℕ) := by
    calc
      (r : ℕ∞) ≤ (Ideal.span (Set.range (fun i => MvPolynomial.map (algebraMap k K) (F i)))).height := h1
      _ ≤ (Ideal.span (Set.range F_tilde)).height + s := h2
      _ ≤ (Ideal.span (Set.range F_frob)).height + s := by gcongr
      _ ≤ ((Ideal.span (Set.range H)).height + c) + s := by gcongr
      _ = (Ideal.span (Set.range H)).height + (c + s : ℕ) := by push_cast; rw [add_assoc]
  -- Convert `r ≤ ht(H) + (c + s)` to `(r - c - s : ℕ) ≤ ht(H)`
  cases hht : (Ideal.span (Set.range H)).height with
  | top => exact le_top
  | coe n =>
    rw [hht] at hchain
    norm_cast at hchain ⊢
    omega

end CoreHeightBound

end ChernPoly
