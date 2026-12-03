import Unique

namespace FiniteET

open Finset

def sortedPair (x y : ℕ) := (min x y,max x y)

theorem sorted_decode {a b c e : ℕ} (h : sortedPair a b=sortedPair c e) :
    (a=c ∧ b=e) ∨ (a=e ∧ b=c) := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change min a b=min c e at h₁
  change max a b=max c e at h₂
  omega

/-- If one color contains disjoint full g-term blocks of the same positive
step and has self cap g, the set of starts must be Sidon. Disjointness and
uniqueness of a position in a block are stated as injectivity of labels. -/
theorem sidon_of_blocks {g t : ℕ} {A S : Finset ℕ} (hg : 0 < g)
    (inside : ∀ s∈S,∀ i < g,s+i*t∈A)
    (labels : ∀ s∈S,∀ u∈S,∀ i < g,∀ j < g,s+i*t=u+j*t → s=u ∧ i=j)
    (cap : ∀ n,(selfPairs A n).card ≤ g) : Sidon S := by
  let pair (s u i : ℕ) := sortedPair (s+i*t) (u+(g-1-i)*t)
  have valid (s u i : ℕ) (hs : s∈S) (hu : u∈S) (ii : i < g) :
      pair s u i∈selfPairs A (s+u+(g-1)*t) := by
    have jj : g-1-i < g := by omega
    have a := inside s hs i ii
    have b := inside u hu (g-1-i) jj
    have sum : i*t+(g-1-i)*t=(g-1)*t := by rw [←Nat.add_mul,show i+(g-1-i)=g-1 by omega]
    apply mem_self.mpr
    dsimp [pair,sortedPair]
    by_cases small : s+i*t ≤ u+(g-1-i)*t
    · simp [a,b,small]; omega
    · have big : u+(g-1-i)*t ≤ s+i*t := by omega
      simp [a,b,big]; omega
  have decode (s u c e i j : ℕ) (hs : s∈S) (hu : u∈S) (hc : c∈S) (he : e∈S)
      (ii : i < g) (jj : j < g) (su : s ≤ u) (ce : c ≤ e)
      (eq : pair s u i=pair c e j) : s=c ∧ u=e ∧ (s < u → i=j) := by
    rcases sorted_decode eq with ⟨l,r⟩|⟨l,r⟩
    · obtain ⟨s₁,i₁⟩ := labels s hs c hc i ii j jj l
      obtain ⟨s₂,_⟩ := labels u hu e he (g-1-i) (by omega) (g-1-j) (by omega) r
      tauto
    · obtain ⟨s₁,_⟩ := labels s hs e he i ii (g-1-j) (by omega) l
      obtain ⟨s₂,_⟩ := labels u hu c hc (g-1-i) (by omega) j jj r
      exact ⟨by omega,by omega,by omega⟩
  have force (s u c e : ℕ) (hs : s∈S) (hu : u∈S) (hc : c∈S) (he : e∈S)
      (su : s < u) (ce : c ≤ e) (eq : s+u=c+e) : s=c ∧ u=e := by
    by_contra ne
    let R:=(range g).image (pair s u)
    let extra:=pair c e 0
    have counted : R.card=g := by
      dsimp [R]
      rw [card_image_of_injOn,card_range]
      intro i hi j hj h
      exact (decode s u s u i j hs hu hs hu (mem_range.mp hi) (mem_range.mp hj) su.le su.le h).2.2 su
    have absent : extra∉R := by
      intro h
      obtain ⟨i,hi,hit⟩:=mem_image.mp h
      have dec:=decode s u c e i 0 hs hu hc he (mem_range.mp hi) hg su.le ce hit
      exact ne ⟨dec.1,dec.2.1⟩
    have allIn : insert extra R⊆selfPairs A (s+u+(g-1)*t) := by
      intro z hz
      rcases mem_insert.mp hz with rfl|hr
      · simpa [eq,extra] using valid c e 0 hc he hg
      · obtain ⟨i,hi,rfl⟩:=mem_image.mp hr
        exact valid s u i hs hu (mem_range.mp hi)
    have impossible := (card_le_card allIn).trans (cap _)
    rw [card_insert_of_notMem absent,counted] at impossible
    omega
  intro s hs u hu c hc e he su ce eq
  by_cases apart : s < u
  · exact force s u c e hs hu hc he apart ce eq
  by_cases apart' : c < e
  · obtain ⟨a,b⟩:=force c e s u hc he hs hu apart' su eq.symm
    exact ⟨a.symm,b.symm⟩
  exact ⟨by omega,by omega⟩

#print axioms sidon_of_blocks
end FiniteET
