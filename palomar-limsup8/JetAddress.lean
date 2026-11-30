module

public import JetForms

@[expose] public section

namespace ETJets
abbrev Key := Nat × Nat × Nat
def key (p q : Pt) : Key :=
  let i := min p.1 p.2
  let j := min q.1 q.2
  (p.1+p.2, min i j,max i j)
def indexOf (k i j : Nat) : Idx := idOf (offset k + j*(j+1)/2+i)
def decode (x : Idx) : Key :=
  let k := ((List.range 33).reverse.find? (fun k ↦ offset k ≤ x.val)).getD 0
  let n := x.val-offset k
  let j := ((List.range 17).reverse.find? (fun j ↦ j*(j+1)/2 ≤ n)).getD 0
  (k,n-j*(j+1)/2,j)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem valid_codes : ∀ k : Fin 33, ∀ j : Fin (k.val/2+1), ∀ i : Fin (j.val+1),
    (indexOf k i j ≠ 0 ∧ decode (indexOf k i j) = (k.val,i.val,j.val)) := by decide +kernel

theorem decode_address {p q : Pt} (hm : p.1+p.2=q.1+q.2) (hd : p.1+p.2≤32) :
    address p q ≠ 0 ∧ decode (address p q) = key p q := by
  obtain ⟨i,j⟩ := p
  obtain ⟨u,v⟩ := q
  simp only at hm hd
  let k := i+j
  let b := max (min i j) (min u v)
  let a := min (min i j) (min u v)
  have hk : k<33 := by dsimp [k]; omega
  have hb : b<k/2+1 := by dsimp [b,k]; omega
  have ha : a<b+1 := by dsimp [a,b]; omega
  exact valid_codes ⟨k,hk⟩ ⟨b,hb⟩ ⟨a,ha⟩

theorem pTerms_spec {k : Nat} {p : Pt} (h : p ∈ pTerms k) :
    p.1+p.2=k ∧ p.1≤p.2 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hi
  dsimp
  omega

theorem hTerms_spec {g : Nat} (hg : g≤32) {p : Pt} (h : p ∈ hTerms g) :
    p.1=p.2+g ∧ p.1+p.2≤32 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hi
  dsimp
  omega

#print axioms decode_address
end ETJets
