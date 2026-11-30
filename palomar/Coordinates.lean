module

public import FiberGeometry

@[expose] public section

namespace LogBound
open Finset
noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def takeLinear (K : Type*) [Field K] {d k : ℕ} (hk : k ≤ d) :
    Word K d →ₗ[K] Word K k where
  toFun z := takeWord z hk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem take_surjective {d k : ℕ} (hk : k ≤ d) : Function.Surjective (takeLinear K hk) := by
  intro w
  refine ⟨fun j ↦ if h : j.val < k then w ⟨j.val,h⟩ else 0, ?_⟩
  funext j
  change (if h : j.val < k then w ⟨j.val,h⟩ else 0) = w j
  simp [j.isLt]

@[simp] theorem word_card (p d : ℕ) [NeZero p] : Fintype.card (Word (ZMod p) d) = p^(2*d) := by
  simp [Word,Fintype.card_prod, pow_mul, pow_two]

variable [Fintype V] [DecidableEq V] [Fintype (V →ₗ[K] V)]

private theorem mean_kernel :
    mean (fun G : V →ₗ[K] V ↦ ((univ.filter fun x ↦ G x = 0).card : ℝ)) ≤ 2 := by
  classical
  simp_rw [natCast_card_filter, mean_sum]
  have h (x : V) : mean (fun G : V →ₗ[K] V ↦ if G x = 0 then 1 else 0) ≤
      (if x = 0 then 1 else 0) + 1 / (Fintype.card V : ℝ) := by
    by_cases hx : x = 0
    · simp [hx]
    · simp only [hx, ite_false, zero_add, mean_indicator]
      exact (projection_one (LinearMap.id : V →ₗ[K] V) Function.surjective_id hx).le
  apply (sum_le_sum (s := (univ : Finset V)) fun x _ ↦ h x).trans
  norm_num [sum_add_distrib, ne_of_gt (Fintype.card_pos (α := V))]

omit [Fintype (V →ₗ[K] V)] in
private theorem injective_of_small_kernel [Fintype K] (G : V →ₗ[K] V)
    (h : (univ.filter fun x ↦ G x = 0).card < Fintype.card K) : Function.Injective G := by
  classical
  intro a b hab
  by_contra hne
  have hh : Fintype.card K ≤ (univ.filter fun x ↦ G x = 0).card := by
    rw [← card_univ (α := K)]
    apply card_le_card_of_injOn (fun t : K ↦ t • (a-b))
    · intro t _
      simp [map_smul, hab]
    · exact (smul_left_injective K (sub_ne_zero.mpr hne)).injOn
  omega

/-- One invertible system of coordinates satisfies the second moment estimate
at depth four and the triple count estimates at all depths simultaneously. -/
theorem good_moments (p A : ℕ) [Fact p.Prime] (hp : 38 < p) (hA : 0 < A)
    (D : Finset (Word (ZMod p) 16)) (hD : D.card ≤ A*p^16) :
    ∃ G : Word (ZMod p) 16 ≃ₗ[ZMod p] Word (ZMod p) 16,
      energy D (fun a ↦ takeWord (G a) (by decide : 4 ≤ 16)) ≤ 19 * ((A:ℝ)*p^16) ∧
      ∀ i : Fin 17, tripleCount (ZMod p) D
        (fun a ↦ takeWord (G a) (show i.val ≤ 16 by omega)) ≤
          19 * ((A:ℝ)*p^16)^3 / (p:ℝ)^(4*i.val) := by
  classical
  let K := ZMod p
  let V := Word K 16
  let Ω := V →ₗ[K] V
  let : Fintype Ω := Fintype.ofInjective (fun G : Ω ↦ (G : V → V)) DFunLike.coe_injective
  let w : ℝ := (A:ℝ)*p^16
  have hw : 0 < w := by dsimp [w]; positivity
  have hd : D.card ≤ w := by dsimp [w]; exact_mod_cast hD
  let proj (i : Fin 17) := takeLinear K (show i.val ≤ 16 by omega)
  let test : Option (Option (Fin 17)) → Ω → ℝ
    | none => fun G ↦ (univ.filter fun x ↦ G x = 0).card
    | some none => fun G ↦ energy D (fun a ↦ proj 4 (G a))
    | some (some i) => fun G ↦ tripleCount K D (fun a ↦ proj i (G a))
  let budget : Option (Option (Fin 17)) → ℝ
    | none => 2
    | some none => w
    | some (some i) => w^3 / (p:ℝ)^(4*i.val)
  obtain ⟨G,hG⟩ := simultaneous_means test budget (by
    rintro (_ | (_ | i))
    · norm_num [budget]
    · exact hw
    · dsimp [budget]; positivity) (by
    rintro (_ | (_ | i)) G
    · dsimp [test]; positivity
    · exact sum_nonneg fun _ _ ↦ sq_nonneg _
    · dsimp [test,tripleCount]; positivity) (by
    rintro (_ | (_ | i))
    · exact mean_kernel
    · exact (mean_energy (proj 4) (take_surjective _) D).trans hd
    · apply (mean_triples (proj i) (take_surjective _) D).trans
      change _ / (Fintype.card (Word (ZMod p) i.val) : ℝ)^2 ≤ w^3 / (p:ℝ)^(4*i.val)
      rw [word_card, Nat.cast_pow, ← pow_mul]
      rw [show 2*i.val*2=4*i.val by omega]
      gcongr)
  have hk := hG none
  simp only [test,budget,Fintype.card_option,Fintype.card_fin] at hk
  have hk' : (univ.filter (fun x ↦ G x = 0)).card ≤ 38 := by exact_mod_cast hk
  have inj := injective_of_small_kernel G (by simpa [K] using lt_of_le_of_lt hk' hp)
  refine ⟨LinearEquiv.ofInjectiveEndo G inj, ?_, fun i ↦ ?_⟩
  · exact hG (some none)
  · calc
      _ ≤ _ := hG (some (some i))
      _ = _ := by simp [budget,w]; ring

#print axioms good_moments
end
end LogBound
