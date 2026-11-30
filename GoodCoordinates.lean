module

public import Coordinates

@[expose] public section

namespace LogBound
open Finset
noncomputable section

abbrev Space (p : ℕ) := Word (ZMod p) 16

def prefixFiber {p i : ℕ} [Fact p.Prime] (hi : i ≤ 16) (D : Finset (Space p))
    (G : Space p ≃ₗ[ZMod p] Space p) (q : Word (ZMod p) i) :=
  fiber D (fun a ↦ takeWord (G a) hi) q

structure GoodCoordinates {p : ℕ} [Fact p.Prime] (D : Finset (Space p))
    (G : Space p ≃ₗ[ZMod p] Space p) (B : ℕ) : Prop where
  four : ∀ q, (prefixFiber (by decide : 4 ≤ 16) D G q).card ≤ B*p^8
  middle : ∀ i k (hi : i ≤ 16), 1 ≤ k → 48 ≤ 4*i+3*k →
    ∀ q, (prefixFiber hi D G q).card ≤ B*p^k
  terminal : ∀ q, OnLine (ZMod p) (prefixFiber (by decide : 13 ≤ 16) D G q)

/-- The integer-power fiber bounds for the block depths in PLAN.md. -/
theorem good_coordinates (p A : ℕ) [Fact p.Prime] (hp : 40*A+38 < p) (hA : 0 < A)
    (D : Finset (Space p)) (hD : D.card ≤ A*p^16) :
    ∃ G : Space p ≃ₗ[ZMod p] Space p, GoodCoordinates D G (40*A) := by
  obtain ⟨G,hen,htr⟩ := good_moments p A (by omega) hA D hD
  have p1 : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have a1 : 1 ≤ (A:ℝ) := by exact_mod_cast hA
  have pp : 0 < (p:ℝ) := by linarith
  have coeff : 19*(A:ℝ)^3 ≤ (20*A)^3 := by nlinarith [show 0 ≤ (A:ℝ)^3 by positivity]
  refine ⟨G,?_,?_,?_⟩
  · intro q
    let m : ℝ := (prefixFiber (by decide : 4 ≤ 16) D G q).card
    have he := (single_le_sum (s := univ)
      (f := fun z ↦ (((prefixFiber (by decide : 4 ≤ 16) D G z).card : ℝ)
        - D.card / (Fintype.card (Word (ZMod p) 4) : ℝ))^2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ q)).trans hen
    change (m-_)^2 ≤ _ at he
    rw [word_card] at he
    norm_num only [Nat.reduceMul,Nat.cast_pow] at he
    have dcap : (D.card : ℝ) / p^8 ≤ A*p^8 := by
      apply (div_le_iff₀ (pow_pos pp 8)).mpr
      calc
        _ ≤ (A:ℝ)*p^16 := by exact_mod_cast hD
        _ = _ := by ring
    have hsq : 19*((A:ℝ)*p^16) ≤ (20*A*p^8)^2 := by
      have h : 19*(A:ℝ) ≤ (20*A)^2 := by nlinarith [sq_nonneg ((A:ℝ)-1)]
      calc
        _ = (19*(A:ℝ))*(p:ℝ)^16 := by ring
        _ ≤ (20*(A:ℝ))^2*(p:ℝ)^16 := by gcongr
        _ = _ := by ring
    have habs := abs_le_of_sq_le_sq' (he.trans hsq) (show 0 ≤ (20:ℝ)*A*p^8 by positivity)
    have hm : m ≤ 40*A*p^8 := by linarith [le_abs_self (m-D.card/(p:ℝ)^8), show 0 ≤ (A:ℝ)*p^8 by positivity]
    dsimp only [m] at hm
    exact_mod_cast hm
  · intro i k hi hk he q
    let j : Fin 17 := ⟨i,by omega⟩
    have hb : p ≤ (20*A)*p^k := by
      calc
        p = p^1 := by simp
        _ ≤ p^k := Nat.pow_le_pow_right (by omega) hk
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
    have hh : tripleCount (ZMod p) D (fun a ↦ takeWord (G a) hi) ≤ (((20*A)*p^k : ℕ):ℝ)^3 := by
      apply (htr j).trans
      apply (div_le_iff₀ (pow_pos pp _)).mpr
      push_cast
      change 19*((A:ℝ)*p^16)^3 ≤ (20*A*p^k)^3*p^(4*i)
      calc
        _ = (19*(A:ℝ)^3)*(p:ℝ)^48 := by ring
        _ ≤ (20*(A:ℝ))^3*(p:ℝ)^(4*i+3*k) := by gcongr
        _ = _ := by rw [pow_add, mul_comm 3 k, pow_mul (p:ℝ) k 3]; ring
    have H := fiber_card_of_triples D (fun a ↦ takeWord (G a) hi) q _ (by simpa using hb) hh
    simpa only [prefixFiber, ← Nat.mul_assoc, show ∀ a : ℕ, 2*(20*a)=40*a by intro; omega] using H
  · intro q
    apply onLine_of_no_triples
    have H := (fiber_triples_le (K := ZMod p) D
      (fun a ↦ takeWord (G a) (by decide : 13 ≤ 16)) q).trans (htr (13 : Fin 17))
    have ha : (20:ℝ)*A < p := by exact_mod_cast (show 20*A < p by omega)
    have csmall : 19*(A:ℝ)^3 < p^4 := calc
      _ ≤ _ := coeff
      _ < (p:ℝ)^3 := by gcongr
      _ ≤ _ := pow_le_pow_right₀ p1 (by decide)
    have ht : 19*((A:ℝ)*p^16)^3 / p^52 < 1 := by
      apply (div_lt_one (pow_pos pp _)).mpr
      calc
        _ = (19*(A:ℝ)^3)*(p:ℝ)^48 := by ring
        _ < (p:ℝ)^4*(p:ℝ)^48 := mul_lt_mul_of_pos_right csmall (pow_pos pp _)
        _ = _ := by ring
    have small := H.trans_lt ht
    have hn : (triples (ZMod p) (prefixFiber (by decide : 13 ≤ 16) D G q)).card < 1 := by
      exact_mod_cast small
    omega

#print axioms good_coordinates
end
end LogBound
