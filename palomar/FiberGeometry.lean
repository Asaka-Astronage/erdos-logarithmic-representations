module

public import ProjectionMoments

@[expose] public section

namespace LogBound
open Finset
noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def OnLine (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] (S : Finset V) :=
  ∃ a h : V, ∀ c ∈ S, ∃ t : K, c = a + t • h

theorem onLine_of_no_triples (S : Finset V) (h : (triples K S).card = 0) : OnLine K S := by
  classical
  by_cases he : S.Nonempty
  · obtain ⟨a,ha⟩ := he
    by_cases hp : ∃ b ∈ S, b ≠ a
    · obtain ⟨b,hb,hba⟩ := hp
      refine ⟨a,b-a,fun c hc ↦ ?_⟩
      have hh : c-a ∈ Submodule.span K {b-a} := by
        by_contra hn
        have H : (a,b,c) ∈ triples K S :=
          mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,hc⟩⟩,hba,hn⟩
        rw [card_eq_zero.mp h] at H
        exact notMem_empty _ H
      obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hh
      exact ⟨t,by rw [ht]; abel⟩
    · push Not at hp
      exact ⟨a,0,fun c hc ↦ ⟨0,by simp [hp c hc]⟩⟩
  · exact ⟨0,0,fun c hc ↦ (he ⟨c,hc⟩).elim⟩

theorem triple_lower [Fintype K] (S : Finset V) :
    S.card * (S.card-1) * (S.card-Fintype.card K) ≤ (triples K S).card := by
  classical
  let m := S.card
  let p := Fintype.card K
  have cap (a b : V) (h : b ≠ a) :
      m - p ≤ (S.filter fun c ↦ independentTriple (K := K) a b c).card := by
    let bad := S.filter fun c ↦ ¬independentTriple (K := K) a b c
    have sub : bad ⊆ univ.image (fun t : K ↦ a + t • (b-a)) := by
      intro c hc
      have hc' : c-a ∈ Submodule.span K {b-a} := by
        simpa [independentTriple, h] using (mem_filter.mp hc).2
      obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hc'
      exact mem_image.mpr ⟨t,mem_univ _,by rw [ht]; abel⟩
    have hh : bad.card ≤ p := (card_le_card sub).trans (card_image_le.trans (by simp [p]))
    have add := card_filter_add_card_filter_not (s := S) (fun c ↦ independentTriple (K := K) a b c)
    change _ + bad.card = m at add
    omega
  have rows (a : V) (ha : a ∈ S) :
      (m-1)*(m-p) ≤ ∑ b ∈ S, (S.filter fun c ↦ independentTriple (K := K) a b c).card := by
    calc
      _ = ∑ _b ∈ S.erase a, (m-p) := by simp [m,card_erase_of_mem ha]
      _ ≤ ∑ b ∈ S.erase a, (S.filter fun c ↦ independentTriple (K := K) a b c).card :=
        sum_le_sum fun b hb ↦ cap a b (ne_of_mem_erase hb)
      _ ≤ _ := sum_le_sum_of_subset (erase_subset a S)
  calc
    _ = ∑ _a ∈ S, ((m-1)*(m-p)) := by simp [m,p,Nat.mul_assoc]
    _ ≤ _ := sum_le_sum rows
    _ = _ := by
      unfold triples
      simp only [card_filter, sum_product]

/-- Move the triples of a single fiber into the global collision count. -/
theorem fiber_triples_le {W : Type*} [DecidableEq W] (D : Finset V) (f : V → W) (z : W) :
    ((triples K (fiber D f z)).card : ℝ) ≤ tripleCount K D f := by
  classical
  unfold tripleCount
  apply Nat.cast_le.mpr <| card_le_card ?_
  rintro ⟨a,b,c⟩ h
  obtain ⟨hm,ht⟩ := mem_filter.mp h
  obtain ⟨ha,hbc⟩ := mem_product.mp hm
  obtain ⟨hb,hc⟩ := mem_product.mp hbc
  obtain ⟨ha,hea⟩ := mem_filter.mp ha
  obtain ⟨hb,heb⟩ := mem_filter.mp hb
  obtain ⟨hc,hec⟩ := mem_filter.mp hc
  simp only [triples, mem_filter, mem_product]
  exact ⟨⟨⟨ha,hb,hc⟩,ht⟩,heb.trans hea.symm,hec.trans hea.symm⟩

/-- A convenient integer threshold for a bound on the real triple count. -/
theorem fiber_card_of_triples [Fintype K] {W : Type*} [DecidableEq W]
    (D : Finset V) (f : V → W) (z : W) (B : ℕ) (hp : Fintype.card K ≤ B)
    (ht : tripleCount K D f ≤ (B:ℝ)^3) : (fiber D f z).card ≤ 2*B := by
  let S := fiber D f z
  by_contra! h
  change 2*B < S.card at h
  have pos := Fintype.card_pos (α := K)
  have h1 : B < S.card := by omega
  have h2 : B < S.card - 1 := by omega
  have h3 : B < S.card - Fintype.card K := by omega
  have hh : B^3 < S.card*(S.card-1)*(S.card-Fintype.card K) := by
    rw [pow_succ, pow_two]
    gcongr
  have hn := hh.trans_le (triple_lower (K := K) S)
  have hr : (B:ℝ)^3 < (triples K S).card := by exact_mod_cast hn
  exact (hr.trans_le ((fiber_triples_le D f z).trans ht)).false

#print axioms onLine_of_no_triples
#print axioms triple_lower
#print axioms fiber_card_of_triples
end
end LogBound
