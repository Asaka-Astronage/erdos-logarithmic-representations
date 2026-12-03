import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

open Finset

namespace LineTwo

def pairs (A B : Finset ℤ) (n : ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ B).filter (fun z => z.1 + z.2 = n)

@[simp] theorem mem_pairs {A B : Finset ℤ} {n : ℤ} {z : ℤ × ℤ} :
    z ∈ pairs A B n ↔ z.1 ∈ A ∧ z.2 ∈ B ∧ z.1 + z.2 = n := by
  simp [pairs, and_assoc]

/-- A container for the sumset bounds the number of selected pairs. -/
theorem pair_mass (A B T : Finset ℤ) (g : ℕ)
    (support : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ T)
    (cap : ∀ n ∈ T, (pairs A B n).card ≤ g) :
    A.card * B.card ≤ T.card * g := by
  by_contra! h
  have hsize : T.card * g < (A ×ˢ B).card := by simpa using h
  obtain ⟨n, hn, hlarge⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := A ×ˢ B) (t := T) (f := fun z : ℤ × ℤ => z.1 + z.2)
      (fun z hz => support z.1 (Finset.mem_product.mp hz).1 z.2
        (Finset.mem_product.mp hz).2) hsize
  exact Nat.not_lt_of_ge (cap n hn) hlarge

/-- At a fixed original sum, replacing the second point preserves distinctness
even when the replacement map is many-to-one. -/
theorem displacement (A S B E : Finset ℤ) (f : ℤ → ℤ) (n : ℤ) (g : ℕ)
    (maps : ∀ s ∈ S, f s ∈ B) (errors : ∀ s ∈ S, f s - s ∈ E)
    (cap : ∀ d ∈ E, (pairs A B (n + d)).card ≤ g) :
    (pairs A S n).card ≤ E.card * g := by
  classical
  by_contra! h
  let delta := fun z : ℤ × ℤ => f z.2 - z.2
  obtain ⟨d, hd, hlarge⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := pairs A S n) (t := E) (f := delta)
      (fun z hz => errors z.2 (mem_pairs.mp hz).2.1) h
  let F := (pairs A S n).filter (fun z => delta z = d)
  have hbound : F.card ≤ (pairs A B (n+d)).card := by
    apply Finset.card_le_card_of_injOn (fun z : ℤ × ℤ => (z.1, f z.2))
    · intro z hz
      obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
      obtain ⟨ha, hs, hn⟩ := mem_pairs.mp hz
      change f z.2 - z.2 = d at he
      exact mem_pairs.mpr ⟨ha, maps _ hs, by dsimp; omega⟩
    · intro z hz w hw heq
      have hz' := (mem_pairs.mp (Finset.mem_filter.mp hz).1).2.2
      have hw' := (mem_pairs.mp (Finset.mem_filter.mp hw).1).2.2
      have hh := congrArg (fun q : ℤ × ℤ => q.1) heq
      change z.1 = w.1 at hh
      exact Prod.ext hh (by omega)
  exact Nat.not_lt_of_ge (hbound.trans (cap d hd)) hlarge

/-- Fraction of a selected block lying within a prescribed set of signed
offsets of the opposite set, in integer product form. -/
theorem nearby_mass (A S B E T : Finset ℤ) (f : ℤ → ℤ) (g : ℕ)
    (maps : ∀ s ∈ S, f s ∈ B) (errors : ∀ s ∈ S, f s - s ∈ E)
    (support : ∀ a ∈ A, ∀ s ∈ S, a+s ∈ T)
    (cap : ∀ n, (pairs A B n).card ≤ g) :
    A.card * S.card ≤ T.card * (E.card * g) := by
  apply pair_mass A S T _ support
  intro n _
  exact displacement A S B E f n g maps errors (fun d _ => cap (n+d))

section RegularSupport

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A finite menu whose orbit spans cannot miss a nonzero operator. -/
theorem orbit_hit {ι : Type*} (H : ι → Module.End K V) (v : V)
    (spans : Submodule.span K (Set.range fun i => H i v) = ⊤)
    (W : Module.End K V) (hW : W ≠ 0) : ∃ i, W (H i v) ≠ 0 := by
  by_contra! h
  have hle : Submodule.span K (Set.range fun i => H i v) ≤ LinearMap.ker W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact h i
  rw [spans] at hle
  exact hW (LinearMap.ker_eq_top.mp (top_unique hle))

/-- Sandwiching a nonzero word between two orbit connectors. -/
theorem sandwich {ι : Type*} (H : ι → Module.End K V)
    (spans : ∀ v : V, v ≠ 0 → Submodule.span K (Set.range fun i => H i v) = ⊤)
    (T W : Module.End K V) (hT : T ≠ 0) (hW : W ≠ 0) :
    ∃ a b, T.comp ((H a).comp (W.comp ((H b).comp T))) ≠ 0 := by
  have hx : ∃ x, T x ≠ 0 := by
    by_contra! h
    exact hT (LinearMap.ext fun v => h v)
  obtain ⟨x, hx⟩ := hx
  obtain ⟨b, hb⟩ := orbit_hit H _ (spans _ hx) W hW
  obtain ⟨a, ha⟩ := orbit_hit H _ (spans _ hb) T hT
  refine ⟨a, b, fun hzero => ha ?_⟩
  simpa using congrArg (fun f : Module.End K V => f x) hzero

/-- L is a word beginning with the minimal-rank word T, and LT is nonzero
of rank at least that of T. Consequently L maps the whole image of T onto itself. -/
theorem minimal_image [FiniteDimensional K V] (T L : Module.End K V)
    (hle : LinearMap.range L ≤ LinearMap.range T)
    (hrank : Module.finrank K (LinearMap.range T) ≤
       Module.finrank K (LinearMap.range (L.comp T))) :
    (LinearMap.range T).map L = LinearMap.range T := by
  rw [← LinearMap.range_comp]
  exact Submodule.eq_of_le_of_finrank_le ((LinearMap.range_comp_le_range _ _).trans hle) hrank

theorem surviving_products (E : Submodule K V) (hE : E ≠ ⊥)
    (step : Bool → Module.End K V) (onto : ∀ b, E.map (step b) = E)
    (w : List Bool) : (w.map step).prod ≠ 0 := by
  have hmap : E.map (w.map step).prod = E := by
    induction w with
    | nil => exact Submodule.map_id E
    | cons b tail ih =>
      simp only [List.map_cons, List.prod_cons, Module.End.mul_eq_comp,
        Submodule.map_comp, ih, onto]
  intro hz
  rw [hz] at hmap
  exact hE (by simpa using hmap.symm)

end RegularSupport

#print axioms orbit_hit
#print axioms sandwich
#print axioms minimal_image
#print axioms surviving_products
#print axioms pair_mass
#print axioms displacement
#print axioms nearby_mass
end LineTwo

namespace LineTwo.QuarticExample

/-- f(u)+g(z) modulo p; negative coefficients have positive representatives. -/
def residue (p u z : ℕ) : ℕ :=
  (1728*u^4 + 288*u^3 + 60*u^2 + (p-1)*8*u +
    9*z^3 + 2*z + (p-1)) % p

def pairHistogram (p s : ℕ) : ℕ :=
  ((List.range p).map (fun u =>
    ((List.range p).filter (fun z => residue p u z == s)).length)).sum

def fourHistogram (p r : ℕ) : ℕ :=
  ((List.range p).map (fun s =>
    pairHistogram p s * pairHistogram p ((r+p-s)%p))).sum

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem local_counts :
    fourHistogram 5 0 = 105 ∧ fourHistogram 7 3 = 315 ∧
    fourHistogram 11 6 = 1122 := by decide +kernel

theorem missing_fraction :
    1 - (3/2 : ℚ)*(105/5^3)*(315/7^3)*(1122/11^3) = 104/4235 := by norm_num

#print axioms local_counts
#print axioms missing_fraction

end LineTwo.QuarticExample

namespace LineTwo.CriticalAnchors

def projectedPairs (S : Finset ℕ) (m v : ℕ) : Finset (ℕ × ℕ) :=
  let D := S.image (fun a => a % m)
  (D ×ˢ D).filter (fun z => (z.1 + z.2) % m = v)

/-- Covering the interval [m,2m) already makes the projected prefix
a basis of the full cyclic group. -/
theorem prefix_cyclic_cover (S : Finset ℕ) (m v : ℕ) (hv : v < m)
    (covers : ∀ n, m ≤ n → n < 2*m → ∃ a ∈ S, ∃ b ∈ S, a+b = n) :
    (projectedPairs S m v).Nonempty := by
  obtain ⟨a,ha,b,hb,hab⟩ := covers (m+v) (by omega) (by omega)
  refine ⟨(a%m,b%m), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩, ?_⟩⟩
  change (a % m + b % m) % m = v
  rw [← Nat.add_mod, hab, Nat.add_mod_left, Nat.mod_eq_of_lt hv]

/-- A cyclic coefficient of a projected prefix of length B*m is bounded
by the sum of at most 2*B ordinary coefficients of the original prefix. -/
theorem prefix_cyclic_cap (S : Finset ℕ) (B m v g : ℕ) (hm : 0 < m)
    (bounded : ∀ a ∈ S, a < B*m)
    (cap : ∀ n : ℕ, ((S ×ˢ S).filter (fun z => z.1 + z.2 = n)).card ≤ g) :
    (projectedPairs S m v).card ≤ (2*B)*g := by
  let F := (S ×ˢ S).filter (fun z => (z.1 + z.2) % m = v)
  let proj := fun z : ℕ × ℕ => (z.1%m,z.2%m)
  have hsub : projectedPairs S m v ⊆ F.image proj := by
    intro z hz
    obtain ⟨hmemb,hv⟩ := Finset.mem_filter.mp hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hmemb
    obtain ⟨a,ha,hax⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,hby⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨(a,b), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha,hb⟩, ?_⟩, Prod.ext hax hby⟩
    change (a+b)%m = v
    rw [Nat.add_mod, hax, hby]
    exact hv
  have hcard : (projectedPairs S m v).card ≤ F.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  apply hcard.trans
  by_contra! h
  let bucket := fun z : ℕ × ℕ => (z.1 + z.2)/m
  have lands : ∀ z ∈ F, bucket z ∈ Finset.range (2*B) := by
    intro z hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    have ha' := bounded _ ha
    have hb' := bounded _ hb
    calc z.1 + z.2 < B*m + B*m := Nat.add_lt_add ha' hb'
         _ = 2*B*m := by ring
  obtain ⟨q,_,hq⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := F) (t := Finset.range (2*B)) (f := bucket) lands (by simpa using h)
  apply Nat.not_lt_of_ge (b := g) _ hq
  apply le_trans _ (cap (v+m*q))
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hf,he⟩ := Finset.mem_filter.mp hz
  obtain ⟨hpair,hv⟩ := Finset.mem_filter.mp hf
  refine Finset.mem_filter.mpr ⟨hpair, ?_⟩
  change (z.1 + z.2) / m = q at he
  rw [← hv, ← he]
  exact (Nat.mod_add_div (z.1 + z.2) m).symm

#print axioms prefix_cyclic_cover
#print axioms prefix_cyclic_cap
end LineTwo.CriticalAnchors
