module

public import JetAddress
public import JetCheck

@[expose] public section
noncomputable section
namespace ETJets

def quad (ts : List (Pt × Int)) (K : Pt → Pt → ℝ) : ℝ :=
  (ts.map fun (p,x) ↦ (ts.map fun (q,y) ↦ (x:ℝ)*y*K p q).sum).sum

def wTerms (k : Nat) := (pTerms k).map fun p ↦ (p,multiplicity p)
def crossed (K : Pt → Pt → ℝ) (p q : Pt) := K (p.1,q.2) (p.2,q.1)
def cmix (s : List (Pt × Int)) : Int := (s.map fun (p,z) ↦ z*ci p.1).sum
def tr (K : Pt → Pt → ℝ) : ℝ :=
  ((List.range 33).map fun k ↦ ((pTerms k).map fun p ↦
    (multiplicity p * 31^k * 32^(32-k) : Int)*K p p).sum).sum

lemma flat_sum {α β : Type*} [AddMonoid β] (ls : List α) (f : α → List β) :
    (ls.flatMap f).sum = (ls.map fun a ↦ (f a).sum).sum := by
  induction ls with
  | nil => rfl
  | cons a ls ih => simp [ih]

lemma map_sum_neg (l : List ℝ) : (l.map (fun a ↦ -a)).sum = -l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,add_comm]

lemma quad_eq_val (x : Idx → ℝ) (ts : List (Pt × Int)) (ad : Pt → Pt → Idx)
    (K : Pt → Pt → ℝ) (h : ∀ p∈ts, ∀ q∈ts, x (ad p.1 q.1)=K p.1 q.1) :
    valRow x (polar ts ad) = quad ts K := by
  simp only [valRow,polar,List.map_flatMap,flat_sum,Function.comp_def,quad,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  simp [h p hp q hq]

def sortedPt (p : Pt) : Pt := (min p.1 p.2,max p.1 p.2)

structure Kernel where
  K : Pt → Pt → ℝ
  sort : ∀ p q, K (sortedPt p) (sortedPt q) = K p q
  symm : ∀ p q, K q p = K p q
  bounded : ∀ p q, p.1+p.2=q.1+q.2 → p.1+p.2≤32 → |K p q| ≤ (entryBound:ℝ)
  pgram : ∀ k≤32, ∀ v, 0 ≤ quad ((pTerms k).zip v) K
  hgram : ∀ g≤32, ∀ v,
    ((if g=0 then cmix ((hTerms g).zip v) else 0 : Int):ℝ)^2 ≤ quad ((hTerms g).zip v) (crossed K)
  square : ∀ k≤32, quad (wTerms k) K = (squareN:ℝ)
  trace : tr K ≤ ((squareN * 32 * 32^32:Int):ℝ)

def Kernel.lookup (s : Kernel) (i : Idx) : ℝ := if i=0 then 1 else
    let (k,a,b) := decode i
    if k ≤ 32 ∧ a ≤ b ∧ b ≤ k/2 then s.K (a,k-a) (b,k-b) else 0

lemma Kernel.zero (s : Kernel) : s.lookup 0=1 := by simp [lookup]

lemma Kernel.entry (s : Kernel) {p q : Pt} (h : p.1+p.2=q.1+q.2) (hd : p.1+p.2≤32) :
    s.lookup (address p q) = s.K p q := by
  obtain ⟨hne,hkey⟩ := decode_address h hd
  rw [lookup,if_neg hne,hkey, key]
  obtain ⟨i,j⟩ := p
  obtain ⟨u,v⟩ := q
  simp only at *
  have he (a b : Nat) : a+b-min a b=max a b := by omega
  have hv : i+j-min u v=max u v := by omega
  rw [← s.sort (i,j) (u,v)]
  simp only [sortedPt]
  by_cases hl : min i j ≤ min u v
  · simp [min_eq_left hl,max_eq_right hl,hd,hl,show min u v≤(i+j)/2 by omega,he,hv]
  · have hl' := le_of_not_ge hl
    simp [min_eq_right hl',max_eq_left hl',hd,hl',show min i j≤(i+j)/2 by omega,he,hv,s.symm (min i j,max i j) (min u v,max u v)]

lemma Kernel.boundLookup (s : Kernel) {i : Idx} (hi : i ≠ 0) : |s.lookup i|≤(entryBound:ℝ) := by
  rw [lookup,if_neg hi]
  rcases he : decode i with ⟨k,a,b⟩
  dsimp only
  split_ifs with h
  · exact s.bounded _ _ (by dsimp; omega) (by dsimp; omega)
  · norm_num [entryBound,unitN]

lemma Kernel.eqGram (s : Kernel) {k : Nat} (hk : k≤32) (v : List Int) :
    valRow s.lookup (testRow k v) = quad ((pTerms k).zip v) s.K := by
  rw [testRow,if_pos hk]
  apply quad_eq_val
  intro p hp q hq
  have ha := (pTerms_spec (List.of_mem_zip hp).1).1
  have hb := (pTerms_spec (List.of_mem_zip hq).1).1
  exact s.entry (ha.trans hb.symm) (ha.trans_le hk)

lemma Kernel.eqCross (s : Kernel) {g : Nat} (hg : g≤32) (v : List Int) :
    valRow s.lookup (testRow (g+33) v) =
      -((if g=0 then cmix ((hTerms g).zip v) else 0 : Int):ℝ)^2 +
      quad ((hTerms g).zip v) (crossed s.K) := by
  simp only [testRow,show ¬ g+33≤32 by omega,↓reduceIte,Nat.add_sub_cancel,valRow_cons,s.zero,mul_one]
  simp only [Int.cast_neg,Int.cast_pow,cmix]
  congr 1
  apply quad_eq_val
  intro p hp q hq
  obtain ⟨h₁,h₂⟩ := hTerms_spec hg (List.of_mem_zip hp).1
  obtain ⟨h₃,h₄⟩ := hTerms_spec hg (List.of_mem_zip hq).1
  apply s.entry <;> dsimp <;> omega

lemma Kernel.eqSquare (s : Kernel) {k : Nat} (hk : k≤32) : valRow s.lookup (equalityRow k)=0 := by
  simp only [equalityRow,valRow_cons,s.zero,mul_one,Int.cast_neg]
  change -((squareN:Int):ℝ) + valRow _ (polar (wTerms k) _) = 0
  rw [quad_eq_val _ _ _ s.K,s.square k hk,neg_add_cancel]
  intro p hp q hq
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
  have ea := (pTerms_spec ha).1
  have eb := (pTerms_spec hb).1
  exact s.entry (ea.trans eb.symm) (ea.trans_le hk)

lemma Kernel.eqTrace (s : Kernel) : 0 ≤ valRow s.lookup traceRow := by
  have he : valRow s.lookup traceRow = (squareN*32*32^32 : Int) - tr s.K := by
    rw [traceRow,valRow_cons,s.zero,mul_one,sub_eq_add_neg]
    simp only [tr,valRow,List.map_flatMap,flat_sum,Function.comp_def,List.map_map]
    congr 1
    rw [← map_sum_neg]
    apply congrArg List.sum
    rw [List.map_map]
    apply List.map_congr_left
    intro k hk
    simp only [Function.comp_apply]
    rw [← map_sum_neg,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    have he := (pTerms_spec hp).1
    simp [s.entry (p:=p) (q:=p) rfl (he.trans_le (by have := List.mem_range.mp hk; omega))]
  rw [he]
  linarith [s.trace]

theorem noKernel (s : Kernel) : False := by
  apply noFiniteModel
  refine ⟨⟨s.lookup,s.zero,fun _ hi ↦ s.boundLookup hi,?_,fun k hk ↦ s.eqSquare (by omega),s.eqTrace⟩⟩
  intro b hb v
  by_cases h : b≤32
  · rw [s.eqGram h]
    exact s.pgram _ h v
  · let g := b-33
    have hg : g≤32 := by dsimp [g]; omega
    have he : b=g+33 := by dsimp [g]; omega
    rw [he,s.eqCross hg]
    linarith [s.hgram g hg v]
#print axioms noKernel
end ETJets
