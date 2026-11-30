module

public import TableCount
public import Triangular

@[expose] public section

namespace LogBound

open Finset
open scoped BigOperators

noncomputable section
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- An evaluation homomorphism onto a finite additive group has uniform zero fiber. -/
theorem count_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] [DecidableEq B] (f : A →+ B) (hf : Function.Surjective f) :
    ((univ.filter (fun a : A ↦ f a = 0)).card : ℝ) / Fintype.card A =
      1 / Fintype.card B := by
  have h := AddSubgroup.card_ker_mul_card_of_surjective (f := f) hf
  classical
  have e : (↑(univ.filter (fun a : A ↦ f a = 0)) : Type _) ≃ f.ker :=
    Equiv.subtypeEquivRight fun _ ↦ by simp
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  exact_mod_cast (by simpa : (univ.filter (fun a : A ↦ f a = 0)).card * Fintype.card B =
    1 * Fintype.card A)

/-- Specify the value of a linear map on one nonzero vector. -/
theorem prescribe_one {x : V} (hx : x ≠ 0) (w : W) : ∃ f : V →ₗ[K] W, f x = w := by
  obtain ⟨f,_,h⟩ := LinearMap.exists_extend_of_notMem (K := K)
    (0 : (⊥ : Submodule K V) →ₗ[K] W) (by simpa using hx) w
  exact ⟨f,h⟩

/-- Specify two values independently, extending from the first vector's span. -/
theorem prescribe_two {x y : V} (hx : x ≠ 0) (hy : y ∉ Submodule.span K {x})
    (u w : W) : ∃ f : V →ₗ[K] W, f x = u ∧ f y = w := by
  obtain ⟨g,hg⟩ := prescribe_one (K := K) hx u
  let S := Submodule.span K {x}
  obtain ⟨f,hf,hfy⟩ := LinearMap.exists_extend_of_notMem (g.comp S.subtype) hy w
  refine ⟨f,?_,hfy⟩
  exact (DFunLike.congr_fun hf (⟨x,Submodule.subset_span (Set.mem_singleton x)⟩ : S)).trans hg

variable [Fintype W] [DecidableEq W]

/-- All endomorphisms are counted, with a surjective observation map P. -/
theorem projection_one [Fintype (V →ₗ[K] V)] (P : V →ₗ[K] W) (hP : Function.Surjective P)
    {x : V} (hx : x ≠ 0) :
    ((univ.filter (fun G : V →ₗ[K] V ↦ P (G x) = 0)).card : ℝ) /
      Fintype.card (V →ₗ[K] V) = 1 / Fintype.card W := by
  let ev : (V →ₗ[K] V) →+ W :=
    { toFun := fun G ↦ P (G x), map_zero' := by simp, map_add' := by simp }
  apply count_zero ev
  intro a
  obtain ⟨b,hb⟩ := hP a
  obtain ⟨g,hg⟩ := prescribe_one (K := K) hx b
  exact ⟨g,by change P (g x) = a; rw [hg,hb]⟩

theorem projection_two [Fintype (V →ₗ[K] V)] (P : V →ₗ[K] W) (hP : Function.Surjective P)
    {x y : V} (hx : x ≠ 0) (hy : y ∉ Submodule.span K {x}) :
    ((univ.filter (fun G : V →ₗ[K] V ↦ P (G x) = 0 ∧ P (G y) = 0)).card : ℝ) /
      Fintype.card (V →ₗ[K] V) = 1 / (Fintype.card W : ℝ)^2 := by
  let ev : (V →ₗ[K] V) →+ W × W :=
    { toFun := fun G ↦ (P (G x),P (G y)), map_zero' := by simp
      map_add' := by intro f g; ext <;> simp }
  have sur : Function.Surjective ev := by
    rintro ⟨a,b⟩
    obtain ⟨c,hc⟩ := hP a
    obtain ⟨d,hd⟩ := hP b
    obtain ⟨g,hc',hd'⟩ := prescribe_two (K := K) hx hy c d
    exact ⟨g,by change (P (g x),P (g y)) = (a,b); rw [hc',hd',hc,hd]⟩
  simpa [ev, Prod.ext_iff, Fintype.card_prod, pow_two] using count_zero ev sur

#print axioms projection_one
#print axioms projection_two
end
end LogBound
