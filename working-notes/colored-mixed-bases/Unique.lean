import Mathlib

namespace FiniteET

open Finset

def pack (M : ℕ) (P H : Finset ℕ) : Finset ℕ :=
  (H ×ˢ P).image fun v => M * v.1 + v.2

def selfPairs (A : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun v => v.1 ≤ v.2 ∧ v.1 + v.2 = n

def Sidon (H : Finset ℕ) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H, ∀ d ∈ H, a ≤ b → c ≤ d →
    a + b = c + d → a = c ∧ b = d

def UniqueCross (A B : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ∀ x' ∈ A, ∀ y' ∈ B, x+y=x'+y' → x=x' ∧ y=y'

theorem mem_self {A : Finset ℕ} {n : ℕ} {p : ℕ × ℕ} :
    p ∈ selfPairs A n ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2 ∧ p.1+p.2=n := by
  simp [selfPairs, and_assoc]

theorem mem_pack {M x : ℕ} {P H : Finset ℕ} :
    x ∈ pack M P H ↔ ∃ c ∈ H, ∃ r ∈ P, M*c+r=x := by
  simp [pack]
  aesop

theorem decode {M x : ℕ} {P H : Finset ℕ} (hm : 0 < M)
    (hp : ∀ r ∈ P, r < M) (hx : x ∈ pack M P H) :
    x/M ∈ H ∧ x%M ∈ P := by
  obtain ⟨c,hc,r,hr,rfl⟩ := mem_pack.mp hx
  simpa [Nat.mul_add_div hm, Nat.div_eq_of_lt (hp r hr),
    Nat.mul_add_mod, Nat.mod_eq_of_lt (hp r hr)] using And.intro hc hr

/-- Each unordered self-representation is determined by the lower digit
of the smaller summand when the set of upper digits is Sidon. -/
theorem pack_self_bound {M : ℕ} {P H : Finset ℕ} (hm : 0 < M)
    (hp : ∀ r ∈ P, r < M) (hh : Sidon H) (n : ℕ) :
    (selfPairs (pack M P H) n).card ≤ P.card := by
  apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 % M)
  · intro p h
    exact (decode hm hp (mem_self.mp h).1).2
  · rintro ⟨x,y⟩ hp₁ ⟨z,w⟩ hp₂ he
    obtain ⟨hx,hy,hxy,hs⟩ := mem_self.mp hp₁
    obtain ⟨hz,hw,hzw,ht⟩ := mem_self.mp hp₂
    change x%M=z%M at he
    change x+y=n at hs
    change z+w=n at ht
    have hsum : x+y=z+w := hs.trans ht.symm
    have he' : y%M=w%M :=
      Nat.ModEq.add_left_cancel (show x ≡ z [MOD M] from he)
        (show x+y ≡ z+w [MOD M] by rw [hsum])
    have decomposition (a b : ℕ) :
        M*(a/M+b/M)+(a%M+b%M)=a+b := by
      rw [Nat.mul_add]
      have h₁ := Nat.mod_add_div a M
      have h₂ := Nat.mod_add_div b M
      omega
    have hhigh : x/M+y/M=z/M+w/M := by
      apply Nat.mul_left_cancel hm
      have h₁ := decomposition x y
      have h₂ := decomposition z w
      omega
    obtain ⟨h₁,h₂⟩ := hh _ (decode hm hp hx).1 _ (decode hm hp hy).1
      _ (decode hm hp hz).1 _ (decode hm hp hw).1
      (Nat.div_le_div_right hxy) (Nat.div_le_div_right hzw) hhigh
    have hdx := Nat.mod_add_div x M
    have hdy := Nat.mod_add_div y M
    have hdz := Nat.mod_add_div z M
    have hdw := Nat.mod_add_div w M
    rw [h₁,he] at hdx
    rw [h₂,he'] at hdy
    exact Prod.ext (hdx.symm.trans hdz) (hdy.symm.trans hdw)

def highA : Finset ℕ := {0,1,4}
def highB : Finset ℕ := {0,2}

theorem highA_sidon : Sidon highA := by
  unfold Sidon highA
  intro a ha b hb c hc d hd
  simp only [mem_insert, mem_singleton] at ha hb hc hd
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;> decide

theorem highB_sidon : Sidon highB := by
  unfold Sidon highB
  intro a ha b hb c hc d hd
  simp only [mem_insert, mem_singleton] at ha hb hc hd
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> decide

theorem high_cross : UniqueCross highA highB := by
  unfold UniqueCross highA highB
  intro a ha b hb c hc d hd
  simp only [mem_insert, mem_singleton] at ha hb hc hd
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl <;> decide

/-- The low digit interval tiles [0,g*h) with its g-spaced complement. -/
def lowB (g h : ℕ) : Finset ℕ := (range h).image (g*·)
def extremalA (g h : ℕ) := pack (g*h) (range g) highA
def extremalB (g h : ℕ) := pack (g*h) (lowB g h) highB

theorem rem_small {g h p q : ℕ} (hp : p ∈ range g) (hq : q ∈ lowB g h) :
    p+q<g*h := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
  have hi' := mem_range.mp hi
  have hp' := mem_range.mp hp
  calc
    p+g*i < g*(i+1) := by rw [Nat.mul_succ]; omega
    _ ≤ g*h := Nat.mul_le_mul_left _ hi'

theorem construction_self {g h : ℕ} (hg : 0<g) (hh : 0<h) (n : ℕ) :
    (selfPairs (extremalA g h) n).card ≤ g ∧
    (selfPairs (extremalB g h) n).card ≤ h := by
  have hm := Nat.mul_pos hg hh
  have hgM : g≤g*h := by simpa using Nat.mul_le_mul_left g hh
  constructor
  · simpa [extremalA] using pack_self_bound hm
      (fun r (hr : r∈range g) => (mem_range.mp hr).trans_le hgM) highA_sidon n
  · apply le_trans (pack_self_bound hm (fun r hr => by
      simpa using rem_small (g:=g) (h:=h) (p:=0) (mem_range.mpr hg) hr) highB_sidon n)
    exact (Finset.card_image_le.trans_eq (Finset.card_range h))

theorem construction_cross {g h : ℕ} (hg : 0<g) (hh : 0<h) :
    UniqueCross (extremalA g h) (extremalB g h) := by
  intro x hx y hy x' hx' y' hy' he
  obtain ⟨a,ha,p,hp,rfl⟩ := mem_pack.mp hx
  obtain ⟨b,hb,q,hq,rfl⟩ := mem_pack.mp hy
  obtain ⟨c,hc,r,hr,rfl⟩ := mem_pack.mp hx'
  obtain ⟨d,hd,s,hs,rfl⟩ := mem_pack.mp hy'
  have he' : g*h*(a+b)+(p+q) = g*h*(c+d)+(r+s) := by
    simpa only [Nat.mul_add, Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using he
  have hm := Nat.mul_pos hg hh
  have hhi := congrArg (·/(g*h)) he'
  simp [Nat.mul_add_div hm, Nat.div_eq_of_lt (rem_small hp hq),
    Nat.div_eq_of_lt (rem_small hr hs)] at hhi
  obtain ⟨rfl,rfl⟩ := high_cross a ha b hb c hc d hd hhi
  have hlo : p+q=r+s := by omega
  obtain ⟨i,_,rfl⟩ := mem_image.mp hq
  obtain ⟨j,_,rfl⟩ := mem_image.mp hs
  have hpr := congrArg (·%g) hlo
  simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hp),
    Nat.mod_eq_of_lt (mem_range.mp hr)] at hpr
  constructor <;> omega

theorem construction_covers {g h n : ℕ} (hg : 0<g) (hh : 0<h) (hn : n<5*(g*h)) :
    ∃ a ∈ extremalA g h, ∃ b ∈ extremalB g h, a+b=n := by
  have hm := Nat.mul_pos hg hh
  let M := g*h
  let z := n%M
  have hz : z<M := Nat.mod_lt _ hm
  have hn' : n/M<5 := (Nat.div_lt_iff_lt_mul hm).mpr hn
  have high : ∃ a∈highA, ∃ b∈highB, a+b=n/M := by
    generalize he : n/M = k at hn' ⊢
    interval_cases k <;> decide
  obtain ⟨a,ha,b,hb,hab⟩ := high
  have hj : z/g<h := (Nat.div_lt_iff_lt_mul hg).mpr (by simpa [M,Nat.mul_comm] using hz)
  refine ⟨M*a+(z%g),mem_pack.mpr ⟨a,ha,_,mem_range.mpr (Nat.mod_lt _ hg),rfl⟩,
    M*b+g*(z/g),mem_pack.mpr ⟨b,hb,_,mem_image.mpr ⟨z/g,mem_range.mpr hj,rfl⟩,rfl⟩,?_⟩
  have hlow := Nat.mod_add_div z g
  have htotal := Nat.mod_add_div n M
  calc
    _ = M*(a+b)+(z%g+g*(z/g)) := by ring
    _ = n := by rw [hab,hlow]; omega

/-- A single finite lower-bound theorem including the support restriction. -/
theorem construction_realized {g h : ℕ} (hg : 0<g) (hh : 0<h) :
    ∃ A B : Finset ℕ, (∀ x∈A, x<5*(g*h)) ∧ (∀ y∈B, y<5*(g*h)) ∧
      UniqueCross A B ∧ (∀ n,(selfPairs A n).card≤g ∧ (selfPairs B n).card≤h) ∧
      (∀ n<5*(g*h), ∃ x∈A, ∃ y∈B, x+y=n) := by
  refine ⟨extremalA g h,extremalB g h,?_,?_,construction_cross hg hh,
    construction_self hg hh,fun _ hn => construction_covers hg hh hn⟩
  · intro x hx
    obtain ⟨c,hc,r,hr,rfl⟩ := mem_pack.mp hx
    have hr' := mem_range.mp hr
    have hgm : g≤g*h := by simpa using Nat.mul_le_mul_left g hh
    simp only [highA,mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl <;> omega
  · intro y hy
    obtain ⟨c,hc,r,hr,rfl⟩ := mem_pack.mp hy
    have hr' : r<g*h := by simpa using rem_small (g:=g) (p:=0) (mem_range.mpr hg) hr
    simp only [highB,mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl <;> omega

/-- Finite lower-digit peeling. Global uniqueness is used at z+q even
when this collision sum lies beyond the covered prefix. -/
theorem peel_digit {A B : Finset ℕ} {q L : ℕ} (hq : 0<q)
    (a0 : 0∈A) (b0 : 0∈B) (initial : ∀ i<q, i∈A) (bq : q∈B)
    (uniq : UniqueCross A B) (cover : ∀ s<L, ∃ a∈A, ∃ b∈B, a+b=s)
    (t : ℕ) :
    t<L → (t∈A ↔ t-t%q∈A) ∧ (t∈B → t%q=0) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    by_cases zero : t%q=0
    · simp [zero]
    let r := t%q
    let z := t-r
    have hr : 0<r := Nat.pos_of_ne_zero zero
    have hrq : r<q := Nat.mod_lt _ hq
    have hdec : r+z=t := by
      have := Nat.mod_le t q
      dsimp [r,z]
      omega
    have hz : z%q=0 := by
      have hdiv := Nat.mod_add_div t q
      change r+q*(t/q)=t at hdiv
      have h : z=q*(t/q) := by omega
      simp [h]
    change (t∈A ↔ z∈A) ∧ (t∈B → r=0)
    by_cases short : t<q
    · have hrt : r=t := Nat.mod_eq_of_lt short
      have hz0 : z=0 := by omega
      refine ⟨⟨fun _ => hz0 ▸ a0,fun _ => initial t short⟩,?_⟩
      intro hB
      have e := (uniq t (initial t short) 0 b0 0 a0 t hB (by omega)).1
      omega
    obtain ⟨a,ha,b,hb,hab⟩ := cover z (by omega)
    have hbmod := (ih b (by omega) (by omega)).2 hb
    have hamod : a%q=0 := by
      have h := congrArg (·%q) hab
      simpa [Nat.add_mod a b q,hbmod,hz] using h
    by_cases hbzero : b=0
    · have haz : a=z := by omega
      have hzA : z∈A := haz ▸ ha
      have zlarge : q≤z := by
        by_contra! small
        have := Nat.mod_eq_of_lt small
        omega
      have notB : t∉B := by
        intro hBt
        have hlo : q-r∈A := initial _ (by omega)
        have h := (uniq z hzA q bq (q-r) hlo t hBt (by omega)).1
        omega
      obtain ⟨c,hc,e,he,hce⟩ := cover t ht
      by_cases he0 : e=0
      · have hct : c=t := by omega
        exact ⟨⟨fun _ => hzA,fun _ => hct ▸ hc⟩,fun h => (notB h).elim⟩
      have helt : e<t := by
        by_contra! h
        have het : e=t := by omega
        exact notB (het ▸ he)
      have hemod := (ih e helt (by omega)).2 he
      have hcmod : c%q=r := by
        have h := congrArg (·%q) hce
        simpa [r,Nat.add_mod c e q,hemod] using h
      have hcbase := (ih c (by omega) (by omega)).1.mp hc
      have hcr := Nat.mod_le c q
      have e0 := (uniq (c-c%q) hcbase e he z hzA 0 b0 (by omega)).2
      contradiction
    · have har : a+r<t := by omega
      have hmod : (a+r)%q=r := by
        simp [Nat.add_mod a r q,hamod,Nat.mod_eq_of_lt hrq]
      have hbase : a+r-(a+r)%q=a := by omega
      have hAr : a+r∈A := (ih (a+r) har (by omega)).1.mpr (by rwa [hbase])
      have noA : t∉A := fun h => hbzero
        (uniq (a+r) hAr b hb t h 0 b0 (by omega)).2
      have noz : z∉A := fun h => hbzero (uniq a ha b hb z h 0 b0 (by omega)).2
      refine ⟨⟨fun h => (noA h).elim,fun h => (noz h).elim⟩,?_⟩
      intro hB
      have e := (uniq (a+r) hAr b hb 0 a0 t hB (by omega)).1
      omega

/-- The quotient representation problem used by prefix induction. -/
def multiplesIn (q L : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (range L).filter fun n => q*n ∈ A

theorem quotient_unique {q L : ℕ} {A B : Finset ℕ} (hq : 0<q)
    (hu : UniqueCross A B) : UniqueCross (multiplesIn q L A) (multiplesIn q L B) := by
  intro x hx y hy x' hx' y' hy' he
  have h := hu _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2
    _ (mem_filter.mp hx').2 _ (mem_filter.mp hy').2 (by simp [← Nat.mul_add, he])
  exact ⟨Nat.mul_left_cancel hq h.1, Nat.mul_left_cancel hq h.2⟩

theorem quotient_cover {A B : Finset ℕ} {q L s : ℕ} (hq : 0<q) (hs : q*s<L)
    (cover : ∀ t<L, ∃ a∈A, ∃ b∈B, a+b=t)
    (lowerB : ∀ t<L, t∈B → t%q=0) :
    ∃ a∈multiplesIn q L A, ∃ b∈multiplesIn q L B, a+b=s := by
  obtain ⟨x,hx,y,hy,hxy⟩ := cover _ hs
  have hy0 := lowerB y (by omega) hy
  have hx0 : x%q=0 := by
    have h := congrArg (·%q) hxy
    simpa [Nat.add_mod x y q,hy0] using h
  have hxd := Nat.mod_add_div x q
  have hyd := Nat.mod_add_div y q
  rw [hx0,Nat.zero_add] at hxd
  rw [hy0,Nat.zero_add] at hyd
  refine ⟨x/q,mem_filter.mpr ⟨mem_range.mpr (by have := Nat.div_le_self x q; omega),by rwa [hxd]⟩,
    y/q,mem_filter.mpr ⟨mem_range.mpr (by have := Nat.div_le_self y q; omega),by rwa [hyd]⟩,?_⟩
  exact Nat.mul_left_cancel hq (by rwa [Nat.mul_add,hxd,hyd])

abbrev Digits := List (ℕ × Bool)

def span : Digits → ℕ
  | [] => 1
  | (q,_)::rest => q * span rest

def allowed : Digits → Bool → ℕ → Prop
  | [], _, n => n=0
  | (q,owner)::rest, color, n => (owner=color ∨ n%q=0) ∧ allowed rest color (n/q)

def digitSpec (L : ℕ) (A B : Finset ℕ) :=
  ∃ ds : Digits, L ≤ span ds ∧ (∀ p∈ds, 2≤p.1) ∧ ∀ n<L,
    (n∈A ↔ allowed ds true n) ∧ (n∈B ↔ allowed ds false n)

def swapDigits (ds : Digits) : Digits := ds.map fun p => (p.1,!p.2)

theorem span_swap (ds : Digits) : span (swapDigits ds)=span ds := by
  induction ds with
  | nil => rfl
  | cons p rest ih => simpa [span,swapDigits] using congrArg (p.1*·) ih

theorem allowed_swap (ds : Digits) (c : Bool) (n : ℕ) :
    allowed (swapDigits ds) c n ↔ allowed ds (!c) n := by
  induction ds generalizing c n with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨q,owner⟩ := p
    change (((!owner)=c ∨ n%q=0) ∧ allowed (swapDigits rest) c (n/q)) ↔ _
    rw [ih]
    cases c <;> cases owner <;> simp [allowed]

theorem spec_swap {L : ℕ} {A B : Finset ℕ} (h : digitSpec L A B) : digitSpec L B A := by
  obtain ⟨ds,size,rad,rep⟩ := h
  refine ⟨swapDigits ds,by rwa [span_swap],?_,?_⟩
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    exact rad a ha
  · intro n hn
    simpa [allowed_swap] using And.intro (rep n hn).2 (rep n hn).1

/-- The finite-prefix version of digit factorization, allowing the last
block to end before a multiple of the radix. -/
theorem finite_digits (L : ℕ) (A B : Finset ℕ) (a0 : 0∈A) (b0 : 0∈B)
    (hu : UniqueCross A B) (hc : ∀ n<L, ∃ x∈A, ∃ y∈B, x+y=n) : digitSpec L A B := by
  classical
  induction L using Nat.strong_induction_on generalizing A B with
  | ind L ih =>
    by_cases short : L≤1
    · refine ⟨[],short,by simp,?_⟩
      intro n hn
      have hn0 : n=0 := by omega
      subst n
      simp [allowed,a0,b0]
    have base (S T : Finset ℕ) (s0 : 0∈S) (t0 : 0∈T) (one : 1∈S)
        (uniq : UniqueCross S T) (cover : ∀ n<L, ∃ x∈S, ∃ y∈T, x+y=n) :
        digitSpec L S T := by
      by_cases full : ∀ n<L, n∈S
      · refine ⟨[(L,true)],by simp [span],by simpa using (show 2≤L by omega),?_⟩
        intro n hn
        have ht : n∈T ↔ n=0 := by
          constructor
          · intro H
            exact (uniq n (full n hn) 0 t0 0 s0 n H (by omega)).1
          · rintro rfl; exact t0
        simp [allowed,full n hn,ht,Nat.div_eq_of_lt hn,Nat.mod_eq_of_lt hn]
      have bad : ∃ n, n<L ∧ n∉S := by
        by_contra none
        apply full
        intro n hn
        by_contra h
        exact none ⟨n,hn,h⟩
      let q := Nat.find bad
      have qspec : q<L ∧ q∉S := Nat.find_spec bad
      have init : ∀ i<q, i∈S := by
        intro i hi
        by_contra h
        exact Nat.find_min bad hi ⟨by omega,h⟩
      have qtwo : 2≤q := by
        by_contra! h
        have hq : q=0 ∨ q=1 := by omega
        rcases hq with h|h <;> simp_all
      have qpos : 0<q := by omega
      have qb : q∈T := by
        obtain ⟨x,hx,y,hy,e⟩ := cover q qspec.1
        by_contra h
        have hylt : y<q := by
          by_contra! nh
          have h' : q=y := by omega
          exact h (h' ▸ hy)
        have y0 := (uniq y (init y hylt) 0 t0 0 s0 y hy (by omega)).1
        have h' : q=x := by omega
        exact qspec.2 (h' ▸ hx)
      let J := (L-1)/q+1
      have jlt : J<L := by
        have := Nat.div_lt_self (n:=L-1) (k:=q) (by omega) qtwo
        dsimp [J]; omega
      have spec := peel_digit qpos s0 t0 init qb uniq cover
      have cq : ∀ s<J, ∃ x∈multiplesIn q L S, ∃ y∈multiplesIn q L T, x+y=s := by
        intro s hs
        have hl : s≤(L-1)/q := by simpa [J] using hs
        have hm := (Nat.le_div_iff_mul_le qpos).mp hl
        rw [Nat.mul_comm] at hm
        exact quotient_cover qpos (by omega) cover (fun t ht => (spec t ht).2)
      obtain ⟨ds,hspan,hrad,hrep⟩ := ih J jlt (multiplesIn q L S) (multiplesIn q L T)
        (by simp [multiplesIn,s0,show 0<L by omega]) (by simp [multiplesIn,t0,show 0<L by omega])
        (quotient_unique qpos uniq) cq
      have length : L≤q*J := by
        have e := Nat.mod_add_div (L-1) q
        have er := Nat.mod_lt (L-1) qpos
        dsimp [J]; rw [Nat.mul_succ]; omega
      refine ⟨(q,true)::ds,length.trans (Nat.mul_le_mul_left _ hspan),?_,?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl|h
        · exact qtwo
        · exact hrad p h
      · intro n hn
        have nh : n/q<J := by
          have := Nat.div_le_div_right (c:=q) (show n≤L-1 by omega)
          dsimp [J]; omega
        have nx := hrep _ nh
        have mbase : q*(n/q)=n-n%q := by
          have := Nat.mod_add_div n q
          omega
        have inQ (F : Finset ℕ) : n/q∈multiplesIn q L F ↔ n-n%q∈F := by
          simp [multiplesIn,mbase,show n/q<L from nh.trans jlt]
        constructor
        · simpa [allowed,←nx.1,inQ] using (spec n hn).1
        · simp only [allowed,Bool.true_eq_false, false_or,←nx.2,inQ]
          constructor
          · intro hb
            have h0 := (spec n hn).2 hb
            exact ⟨h0,by simpa [h0] using hb⟩
          · rintro ⟨h0,hb⟩
            simpa [h0] using hb
    obtain ⟨x,hx,y,hy,he⟩ := hc 1 (by omega)
    have h : x=1 ∨ y=1 := by omega
    rcases h with rfl|rfl
    · exact base A B a0 b0 hx hu hc
    · apply spec_swap
      apply base B A b0 a0 hy
      · intro b hb a ha b' hb' a' ha' eq
        exact (hu a ha b hb a' ha' b' hb' (by omega)).symm
      · intro n hn
        obtain ⟨a,ha,b,hb,hab⟩ := hc n hn
        exact ⟨b,hb,a,ha,by omega⟩

/-- Full digit blocks are invariant under reflection about a fixed sum. -/
def centered (S : Finset ℕ) (v : ℕ) : Prop := ∀ x∈S, x≤v ∧ v-x∈S

def centerCode (v x : ℕ) : (ℕ × ℕ) × Bool :=
  if x≤v-x then ((x,v-x),true) else ((v-x,x),false)

theorem center_bound {S A : Finset ℕ} {v : ℕ} (sub : S⊆A) (hs : centered S v) :
    S.card ≤ 2*(selfPairs A v).card := by
  have h : S.card ≤ ((selfPairs A v) ×ˢ (univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn (centerCode v)
    · intro x hx
      obtain ⟨hle,hr⟩ := hs x hx
      by_cases small : x≤v-x
      · apply mem_product.mpr
        simp [centerCode,small,mem_self,sub hx,sub hr]
        omega
      · apply mem_product.mpr
        simp [centerCode,small,mem_self,sub hx,sub hr]
        omega
    · intro x _ y _ eq
      by_cases hx : x≤v-x <;> by_cases hy : y≤v-y <;>
        simp [centerCode,hx,hy] at eq <;> tauto
  simpa [Nat.mul_comm] using h

theorem pack_center {M v u : ℕ} {P H : Finset ℕ}
    (hc : centered H v) (hp : centered P u) : centered (pack M P H) (M*v+u) := by
  intro z hz
  obtain ⟨c,hc',r,hr,rfl⟩ := mem_pack.mp hz
  obtain ⟨hle,href⟩ := hc c hc'
  obtain ⟨rle,rref⟩ := hp r hr
  constructor
  · exact Nat.add_le_add (Nat.mul_le_mul_left M hle) rle
  · apply mem_pack.mpr
    refine ⟨v-c,href,u-r,rref,?_⟩
    have e : M*(v-c)+M*c=M*v := by rw [←Nat.mul_add,Nat.sub_add_cancel hle]
    omega

theorem card_pack {M : ℕ} {X H : Finset ℕ} (hM : 0<M) (low : ∀ x∈X, x<M) :
    (pack M X H).card=H.card*X.card := by
  unfold pack
  rw [Finset.card_image_of_injOn,Finset.card_product]
  rintro ⟨a,x⟩ hs ⟨b,y⟩ ht he
  obtain ⟨_,hx⟩ := mem_product.mp hs
  obtain ⟨_,hy⟩ := mem_product.mp ht
  change M*a+x=M*b+y at he
  have e := congrArg (·%M) he
  have ex : x=y := by
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (low x hx), Nat.mod_eq_of_lt (low y hy)] using e
  have hab : a=b := Nat.mul_left_cancel hM (show M*a=M*b by omega)
  exact Prod.ext hab ex

/-- The complete copies and the extra partial copy consume the same
self-representation budget at the two precise center sums used in the paper. -/
theorem copy_budget {M u k g : ℕ} {X Z A : Finset ℕ} (hu : u<M) (hk : 0<k)
    (hc : centered X u) (hz : Z⊆X) (full : pack M X (range k) ⊆ A)
    (tail : ∀ z∈Z, M*k+z∈A) (cap : ∀ n,(selfPairs A n).card≤g) :
    k*X.card≤2*g ∧ 2*Z.card+(k-1)*X.card≤2*g := by
  have hM : 0<M := by omega
  have low : ∀ x∈X,x<M := fun x h => (hc x h).1.trans_lt hu
  have base : ∀ x∈X,x∈A := by
    intro x hx
    apply full
    exact mem_pack.mpr ⟨0,mem_range.mpr hk,x,hx,by simp⟩
  have hrange : centered (range k) (k-1) := by
    intro x hx
    have h := mem_range.mp hx
    exact ⟨by omega,mem_range.mpr (by omega)⟩
  constructor
  · have h := center_bound full (pack_center hrange hc)
    rw [card_pack hM low,card_range] at h
    exact h.trans (Nat.mul_le_mul_left 2 (cap _))
  let I := pack M X (Ico 1 k)
  let R := Z.image (u-·)
  let S := Z.image (M*k+·)
  have hmk : M≤M*k := by simpa using Nat.mul_le_mul_left M hk
  have mid {z : ℕ} (hin : z∈I) : M≤z ∧ z<M*k ∧ z∈A := by
    obtain ⟨j,hj,x,hx,rfl⟩ := mem_pack.mp hin
    obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
    have lower : M≤M*j := by simpa using Nat.mul_le_mul_left M hj₁
    have upper : M*(j+1)≤M*k := Nat.mul_le_mul_left M hj₂
    rw [Nat.mul_succ] at upper
    have hxl := low x hx
    exact ⟨by omega,by omega,full (mem_pack.mpr ⟨j,mem_range.mpr hj₂,x,hx,rfl⟩)⟩
  have hiCenter : centered I (M*k+u) := by
    apply pack_center _ hc
    intro j hj
    obtain ⟨jpos,jlt⟩ := mem_Ico.mp hj
    exact ⟨by omega,mem_Ico.mpr ⟨by omega,by omega⟩⟩
  have rsmall {z : ℕ} (hr : z∈R) : z≤u := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hr
    exact Nat.sub_le _ _
  have slarge {z : ℕ} (hs : z∈S) : M*k≤z := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    omega
  have disIR : Disjoint I R := disjoint_left.mpr fun _ hi hr =>
    by have := (mid hi).1; have := rsmall hr; omega
  have disIS : Disjoint I S := disjoint_left.mpr fun _ hi hs =>
    by have := (mid hi).2.1; have := slarge hs; omega
  have disRS : Disjoint R S := disjoint_left.mpr fun _ hr hs =>
    by have := rsmall hr; have := slarge hs; omega
  have subset : I ∪ R ∪ S ⊆ A := by
    intro z h
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · exact (mid h).2.2
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        exact base _ (hc _ (hz hx)).2
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact tail _ hx
  have reflect : centered (I ∪ R ∪ S) (M*k+u) := by
    intro z h
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · have hv := hiCenter z h
        exact ⟨hv.1,mem_union_left _ (mem_union_left _ hv.2)⟩
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
        have hxu := (hc _ (hz hx)).1
        exact ⟨by omega,mem_union_right _ (mem_image.mpr ⟨x,hx,by omega⟩)⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      have hxu := (hc _ (hz hx)).1
      exact ⟨by omega,mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨x,hx,by omega⟩))⟩
  have cr : R.card=Z.card := by
    apply card_image_of_injOn
    intro x hx y hy he
    have := (hc _ (hz hx)).1
    have := (hc _ (hz hy)).1
    change u-x=u-y at he
    omega
  have cs : S.card=Z.card := by
    apply card_image_of_injOn
    intro x _ y _ he
    change M*k+x=M*k+y at he
    omega
  have ci : I.card=(k-1)*X.card := by
    dsimp only [I]
    rw [card_pack hM low,Nat.card_Ico]
  have h := (center_bound subset reflect).trans (Nat.mul_le_mul_left 2 (cap _))
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨disIS,disRS⟩),
    card_union_of_disjoint disIR,cr,cs,ci] at h
  omega

/-- The gaps used in the truncated-last-block rank argument follow already
from coverage of the low tile. Indices in this lemma start at zero. -/
theorem low_gaps {m a b u j : ℕ} {x y : ℕ → ℕ} (mx : Monotone x) (my : Monotone y)
    (cx : ∀ i<a, x i ≤ u) (smallx : x (j+1) < m) (smally : y (j+1) < m)
    (covers : ∀ n < m, ∃ i < a, ∃ k < b, x i+y k=n) :
    y (j+1) ≤ y j+u+1 ∧ min (x (j+1)) (y (j+1)) ≤ x j+y j+1 := by
  constructor
  · by_contra! H
    obtain ⟨i,hi,k,_,h⟩ := covers (y j+u+1) (by omega)
    by_cases hkj : k≤j
    · have := my hkj
      have := cx i hi
      omega
    · have := my (show j+1 ≤ k by omega)
      omega
  · by_contra! H
    have hx : x j+y j+1 < x (j+1) := lt_of_lt_of_le H (min_le_left _ _)
    have hy : x j+y j+1 < y (j+1) := lt_of_lt_of_le H (min_le_right _ _)
    obtain ⟨i,_,k,_,h⟩ := covers (x j+y j+1) (by omega)
    by_cases hi : i≤j
    · have := mx hi
      by_cases hk : k≤j
      · have := my hk
        omega
      · have := my (show j+1 ≤ k by omega)
        omega
    · have := mx (show j+1 ≤ i by omega)
      omega

/-- Numeric final steps of the two upper-bound arguments. -/
theorem many_blocks {k a b z g h r : ℕ} (hk : 2≤k) (hka : k*a≤2*g)
    (hb : b≤2*h) (hz : 2*z+(k-1)*a≤2*g) (hr : r≤z*b) :
    k*a*b+r ≤ 5*g*h := by
  have hdecomp : (k-1)*a+a=k*a := by
    conv_rhs => rw [show k = (k-1)+1 by omega, Nat.add_mul, one_mul]
  have ha : a≤g := by nlinarith [Nat.mul_le_mul_right a hk]
  have hsum : 2*(k*a+z) ≤ 5*g := by omega
  nlinarith [Nat.mul_le_mul_right b hsum, Nat.mul_le_mul_left (5*g) hb]

theorem rank_partial {m r u x y d : ℕ} (hr : r≤x) (hu : r≤u) (hud : u<d)
    (hm : m≤d+2*u+1+y) (hy : y≤d) (hsmall : min x y+2*u+1≤2*d) :
    m+r ≤ 4*d := by
  rcases le_total x y with h|h
  · rw [min_eq_left h] at hsmall
    omega
  · rw [min_eq_right h] at hsmall
    omega

#print axioms construction_realized
#print axioms copy_budget
#print axioms center_bound
#print axioms pack_center
#print axioms low_gaps
#print axioms finite_digits
#print axioms quotient_unique
#print axioms quotient_cover
#print axioms peel_digit
#print axioms construction_self
#print axioms construction_cross
#print axioms construction_covers
#print axioms many_blocks
#print axioms rank_partial

end FiniteET
