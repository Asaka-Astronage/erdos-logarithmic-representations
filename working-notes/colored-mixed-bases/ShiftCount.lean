import FiniteShifts

namespace FiniteShifts
open Finset

def cut (A : Finset ℕ) (x : ℕ) := A.filter (·≤x)
def band (A : Finset ℕ) (lo hi : ℕ) := A.filter fun x => lo<x ∧ x≤hi

theorem band_cuts (A : Finset ℕ) {x y : ℕ} (h : x≤y) :
    (band A x y).card+(cut A x).card=(cut A y).card := by
  have a : (cut A y).filter (x<·) = band A x y := by ext u; simp [cut,band]; tauto
  have b : (cut A y).filter (fun u => ¬ x<u) = cut A x := by
    ext u; simp [cut]; omega
  rw [← a,← b,card_filter_add_card_filter_not]

theorem matches_cut {A B : Finset ℕ} {d : ℕ} {f : ℕ → ℕ}
    (im : A.image f=B) (inj : Set.InjOn f A)
    (close : ∀ a∈A,a≤f a+d ∧ f a≤a+d) (x : ℕ) :
    (cut A x).card≤(cut B (x+d)).card ∧ (cut B x).card≤(cut A (x+d)).card := by
  constructor
  · apply card_le_card_of_injOn f
    · intro a ha
      obtain ⟨ha,hx⟩:=mem_filter.mp ha
      exact mem_filter.mpr ⟨im ▸ mem_image_of_mem _ ha,by have := (close a ha).2; omega⟩
    · intro a ha b hb eq
      exact inj (mem_filter.mp ha).1 (mem_filter.mp hb).1 eq
  · have sub : cut B x ⊆ (cut A (x+d)).image f := by
      intro b hb
      obtain ⟨hb,hx⟩:=mem_filter.mp hb
      rw [← im] at hb
      obtain ⟨a,ha,rfl⟩:=mem_image.mp hb
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,by have := (close a ha).1; omega⟩,rfl⟩
    exact (card_le_card sub).trans card_image_le

theorem product_upper {A B : Finset ℕ} (cap : ∀ n,(cross A B n).card≤3) (x y : ℕ) :
    (cut A x).card*(cut B y).card≤3*(x+y+1) := by
  let pairs:=cut A x ×ˢ cut B y
  let val (p : ℕ × ℕ) := p.1+p.2
  have maps : ∀ p∈pairs,val p∈range (x+y+1) := by
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩:=mem_product.mp h
    have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2
    simp only [val,mem_range]; omega
  have lim (z : ℕ) (_ : z∈range (x+y+1)) : (pairs.filter fun p => val p=z).card≤3 := by
    apply le_trans (card_le_card (t:=cross A B z) ?_) (cap z)
    rintro ⟨a,b⟩ hp
    obtain ⟨h,hz⟩:=mem_filter.mp hp
    obtain ⟨ha,hb⟩:=mem_product.mp h
    exact mem_cross.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp hb).1,hz⟩
  simpa [pairs] using card_le_mul_card_image_of_maps_to maps 3 lim

theorem product_lower {A B : Finset ℕ} {s x : ℕ}
    (cover : ∀ n, s≤n → n≤x → ∃ a∈A,∃ b∈B,a+b=n) :
    x+1-s≤(cut A x).card*(cut B x).card := by
  let f (p : ℕ × ℕ) := p.1+p.2
  have sub : Icc s x ⊆ (cut A x ×ˢ cut B x).image f := by
    intro n hn
    obtain ⟨hs,hx⟩:=mem_Icc.mp hn
    obtain ⟨a,ha,b,hb,eq⟩:=cover n hs hx
    exact mem_image.mpr ⟨(a,b),mem_product.mpr
      ⟨mem_filter.mpr ⟨ha,by omega⟩,mem_filter.mpr ⟨hb,by omega⟩⟩,eq⟩
  simpa using (card_le_card sub).trans card_image_le

theorem root_counts {A B : Finset ℕ} {s N d y : ℕ}
    (cap : ∀ n,(cross A B n).card≤3)
    (cover : ∀ n,s≤n → n≤N → ∃ a∈A,∃ b∈B,a+b=n)
    (matchCut : ∀ x,(cut A x).card≤(cut B (x+d)).card ∧ (cut B x).card≤(cut A (x+d)).card)
    (yl : 2*(s+d+1)≤y) (yr : y≤N) :
    11*Real.sqrt y≤16*((cut A y).card:ℝ) ∧ ((cut A y).card:ℝ)≤3*Real.sqrt y := by
  have upper := product_upper cap y (y+d)
  have a := Nat.mul_le_mul_left (cut A y).card (matchCut y).1
  have a' : (cut A y).card*(cut A y).card≤9*y := by omega
  have lower := product_lower (x:=y-d) fun n hs hn => cover n hs (by omega)
  have sub : cut A (y-d) ⊆ cut A y := by intro z h; obtain ⟨h,l⟩:=mem_filter.mp h; exact mem_filter.mpr ⟨h,by omega⟩
  have b := Nat.mul_le_mul (card_le_card sub) (matchCut (y-d)).2
  rw [show y-d+d=y by omega] at b
  have b' : y≤2*((cut A y).card*(cut A y).card) := by omega
  have ur : ((cut A y).card:ℝ)*((cut A y).card:ℝ)≤9*y := by exact_mod_cast a'
  have lr : (y:ℝ)≤2*(((cut A y).card:ℝ)*((cut A y).card:ℝ)) := by exact_mod_cast b'
  have sq:=Real.sq_sqrt (x:=(y:ℝ)) (by positivity)
  have pos:=Real.sqrt_nonneg (y:ℝ)
  constructor
  · apply le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg ((cut A y).card:ℝ)]
  · apply le_of_sq_le_sq ?_ (by positivity)
    nlinarith


def offBox {β : Type*} [DecidableEq β] (S : Finset ℕ) (key : ℕ → β) :=
  (S ×ˢ S).filter fun p => key p.1=key p.2 ∧ p.1≠p.2

theorem box_sq {β : Type*} [DecidableEq β] {S : Finset ℕ} {key : ℕ → β} {D : Finset β}
    (maps : ∀ x∈S,key x∈D) :
    S.card^2≤D.card*((offBox S key).card+S.card) := by
  classical
  let U:=(S ×ˢ S).filter fun p => key p.1=key p.2
  let cell (c:β):=S.filter fun x => key x=c
  have mapsU : ∀ p∈U,key p.1∈D := fun p h => maps _ (mem_product.mp (mem_filter.mp h).1).1
  have fiber (c:β) : (U.filter fun p => key p.1=c)=cell c ×ˢ cell c := by
    ext ⟨x,y⟩
    simp [U,cell]
    grind
  have mass : S.card=∑ c∈D,(cell c).card := card_eq_sum_card_fiberwise maps
  have energy : U.card=∑ c∈D,(cell c).card^2 := by
    rw [card_eq_sum_card_fiberwise mapsU]
    apply sum_congr rfl
    intro c _; rw [fiber,card_product,sq]
  have off : U.filter (fun p => p.1≠p.2) = offBox S key := by
    ext ⟨x,y⟩; simp [U,offBox]; tauto
  have diag : U.filter (fun p => ¬ p.1≠p.2) = S.image (fun x => (x,x)) := by
    ext ⟨x,y⟩; simp [U]; aesop
  have diagcard : (S.image fun x => (x,x)).card=S.card :=
    card_image_of_injective _ fun x y h => congrArg Prod.fst h
  have split := card_filter_add_card_filter_not (s:=U) (fun p => p.1≠p.2)
  rw [off,diag,diagcard] at split
  rw [←split] at energy
  rw [energy,mass]
  exact sq_sum_le_card_mul_sum_sq (s:=D) (f:=fun c => (cell c).card)

def nearPairs {ι : Type*} [DecidableEq ι] (A : Finset ℕ) (color : ℕ→ι) (T : ℕ) :=
  (A ×ˢ A).filter fun p => color p.1=color p.2 ∧ p.1≠p.2 ∧ max p.1 p.2-min p.1 p.2<T

theorem near_bound {ι : Type*} [DecidableEq ι] (A : Finset ℕ) (color : ℕ→ι) (T : ℕ)
    (weakC : ∀ c,weak (A.filter fun x => color x=c)) :
    (nearPairs A color T).card≤4*(A.image color).card*T := by
  let U:=nearPairs A color T
  let tag (p : ℕ × ℕ) := (color p.1,(decide (p.1<p.2),max p.1 p.2-min p.1 p.2))
  let D:=A.image color ×ˢ ((univ : Finset Bool) ×ˢ range T)
  have maps : ∀ p∈U,tag p∈D := by
    rintro ⟨x,y⟩ h
    obtain ⟨hp,_,_,hs⟩:=mem_filter.mp h
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_product.mp hp).1,
      mem_product.mpr ⟨mem_univ _,mem_range.mpr hs⟩⟩
  have lim (z:ι × (Bool × ℕ)) (_ : z∈D) : (U.filter fun p => tag p=z).card≤2 := by
    rcases z with ⟨c,o,h⟩
    let S:=A.filter fun x => color x=c
    by_cases pos : 0<h
    · apply le_trans _ (diff_cap (S:=S) (weakC c) pos)
      apply card_le_card_of_injOn (fun p : ℕ × ℕ => min p.1 p.2)
      · rintro ⟨x,y⟩ hxy
        obtain ⟨hp,eq⟩:=mem_filter.mp hxy
        obtain ⟨ins,sc,ne,lt⟩:=mem_filter.mp hp
        obtain ⟨hx,hy⟩:=mem_product.mp ins
        have lab:=congrArg Prod.fst eq
        have delta:=congrArg (fun v => v.2.2) eq
        change color x=c at lab
        change color x=color y at sc
        change max x y-min x y=h at delta
        have pair : x∈S ∧ y∈S := ⟨mem_filter.mpr ⟨hx,lab⟩,mem_filter.mpr ⟨hy,sc ▸ lab⟩⟩
        by_cases l : x≤y
        · have e : min x y=x := min_eq_left l
          have e' : x+h=y := by omega
          change min x y∈S.filter fun a => a+h∈S
          rw [mem_filter,e,e']; exact ⟨pair.1,pair.2⟩
        · have e : min x y=y := min_eq_right (by omega)
          have e' : y+h=x := by omega
          change min x y∈S.filter fun a => a+h∈S
          rw [mem_filter,e,e']; exact ⟨pair.2,pair.1⟩
      · rintro ⟨x,y⟩ hp ⟨u,v⟩ hq heq
        have e := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
        have hd:=congrArg (fun z => z.2.2) e
        have ho:=congrArg (fun z => z.2.1) e
        change max x y-min x y=max u v-min u v at hd
        change decide (x<y)=decide (u<v) at ho
        change min x y=min u v at heq
        by_cases xy : x<y <;> by_cases uv : u<v <;> simp [xy,uv] at ho
        all_goals apply Prod.ext <;> dsimp <;> omega
    · have empty : (U.filter fun p => tag p=(c,o,h))=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro ⟨x,y⟩ hp
        have ne := (mem_filter.mp (mem_filter.mp hp).1).2.2.1
        have hd := congrArg (fun v => v.2.2) (mem_filter.mp hp).2
        change max x y-min x y=h at hd
        change x≠y at ne
        omega
      simp [empty]
  have bound:=card_le_mul_card_image_of_maps_to maps 2 lim
  simpa [U,D,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bound


def bin (T x : ℕ) := (x-1)/T

theorem bin_close {T x y : ℕ} (ht : 0<T) (hx : 0<x) (hy : 0<y) (eq : bin T x=bin T y) :
    max x y-min x y<T := by
  have lx:=Nat.mod_lt (x-1) ht
  have ly:=Nat.mod_lt (y-1) ht
  have ax:=Nat.mod_add_div (x-1) T
  have ay:=Nat.mod_add_div (y-1) T
  change (x-1)/T=(y-1)/T at eq
  rw [eq] at ax
  omega

def neighbors {ι : Type*} [DecidableEq ι] (A : Finset ℕ) (color : ℕ→ι) (T j : ℕ) :=
  offBox (band A (256^j*T) (256^(j+1)*T)) (fun x => (color x,bin T x))

theorem one_layer {A : Finset ℕ} {s N d T j : ℕ} {ι : Type*} [DecidableEq ι]
    (color : ℕ→ι) (hc : 0<(A.image color).card)
    (root : ∀ y,2*(s+d+1)≤y → y≤N →
        11*Real.sqrt y≤16*((cut A y).card:ℝ) ∧ ((cut A y).card:ℝ)≤3*Real.sqrt y)
    (start : 2*(s+d+1)≤T) (size : 576*(A.image color).card^2*256^(j+1)≤T)
    (stop : 256^(j+1)*T≤N) : T≤8*(A.image color).card*(neighbors A color T j).card := by
  let k:=256^(j+1)
  let lo:=256^j*T
  let hi:=k*T
  let S:=band A lo hi
  let C:=A.image color
  let q:=C.card
  let p:=(neighbors A color T j).card
  have kp : 0<k := by dsimp [k]; positivity
  have tp : 0<T := by omega
  have lop : T≤lo := Nat.le_mul_of_pos_left _ (by positivity : 0<256^j)
  have ratio : hi=256*lo := by dsimp [hi,lo,k]; rw [pow_succ]; ring
  have lh : lo≤hi := by omega
  have endHi : hi≤N := stop
  have lower := (root hi (by omega) stop).1
  have upper := (root lo (by omega) (by omega)).2
  have upper' := (root hi (by omega) stop).2
  have cuts : S.card+(cut A lo).card=(cut A hi).card := band_cuts A lh
  have cutsR : (S.card:ℝ)+((cut A lo).card:ℝ)=((cut A hi).card:ℝ) := by exact_mod_cast cuts
  have ratioR : (hi:ℝ)=256*(lo:ℝ) := by exact_mod_cast ratio
  have rroot : Real.sqrt hi=16*Real.sqrt lo := by
    rw [ratioR,Real.sqrt_mul (by norm_num : (0:ℝ)≤256)]
    norm_num
  have sm : Real.sqrt hi≤2*(S.card:ℝ) := by linarith
  have lg : (S.card:ℝ)≤3*Real.sqrt hi := by
    have h : (0:ℝ)≤(cut A lo).card := by positivity
    linarith
  have square : k*T≤4*S.card^2 := by
    have sq:=sq_le_sq₀ (Real.sqrt_nonneg (hi:ℝ)) (by positivity : (0:ℝ)≤2*S.card)
    have hh:=sq.mpr sm
    rw [Real.sq_sqrt (by positivity)] at hh
    have hh' : (hi:ℝ)≤4*(S.card:ℝ)^2 := by nlinarith
    exact_mod_cast hh'
  have small : 8*q*S.card≤T := by
    have bound : (24*(q:ℝ))^2*(hi:ℝ)≤(T:ℝ)^2 := by
      have b : 576*(q:ℝ)^2*(k:ℝ)≤(T:ℝ) := by exact_mod_cast size
      have scale:=mul_le_mul_of_nonneg_right b (by positivity : (0:ℝ)≤T)
      dsimp [hi]; push_cast; nlinarith
    have bb : 24*(q:ℝ)*Real.sqrt hi≤T := by
      apply le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity)]; exact bound
    have m : 8*(q:ℝ)*(S.card:ℝ)≤T := by
      have h:=mul_le_mul_of_nonneg_left lg (by positivity : (0:ℝ)≤8*q)
      linarith
    exact_mod_cast m
  let D:=C ×ˢ range k
  let key (x:ℕ):=(color x,bin T x)
  have maps : ∀ x∈S,key x∈D := by
    intro x hx
    obtain ⟨ha,hlo,hhi⟩:=mem_filter.mp hx
    refine mem_product.mpr ⟨mem_image_of_mem _ ha,mem_range.mpr ?_⟩
    change (x-1)/T<k
    rw [Nat.div_lt_iff_lt_mul tp]
    change x≤k*T at hhi; omega
  have bx:=box_sq maps
  have bx' : S.card^2≤(q*k)*(p+S.card) := by simpa [D,key,p,q,C,neighbors,S,lo,hi,k] using bx
  have tbound : T≤4*q*(p+S.card) := by
    apply Nat.le_of_mul_le_mul_left (c:=k) _ kp
    nlinarith [Nat.mul_le_mul_left 4 bx']
  change T≤8*q*p
  nlinarith [tbound,small]


theorem neighbors_inside {ι : Type*} [DecidableEq ι] (A : Finset ℕ) (color : ℕ→ι) {T : ℕ}
    (tp : 0<T) (j : ℕ) : neighbors A color T j⊆nearPairs A color T := by
  rintro ⟨x,y⟩ h
  obtain ⟨pair,eq,no⟩:=mem_filter.mp h
  obtain ⟨hx,hy⟩:=mem_product.mp pair
  obtain ⟨ax,xl,xu⟩:=mem_filter.mp hx
  obtain ⟨ay,yl,yu⟩:=mem_filter.mp hy
  have ec:=congrArg Prod.fst eq
  have eb:=congrArg Prod.snd eq
  exact mem_filter.mpr ⟨mem_product.mpr ⟨ax,ay⟩,ec,no,bin_close tp (by omega) (by omega) eb⟩

theorem layers_disjoint {ι : Type*} [DecidableEq ι] (A : Finset ℕ) (color : ℕ→ι) (T : ℕ)
    {i j : ℕ} (ij : i<j) : Disjoint (neighbors A color T i) (neighbors A color T j) := by
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ hi hj
  have l:= (mem_filter.mp (mem_product.mp (mem_filter.mp hj).1).1).2.1
  have u:= (mem_filter.mp (mem_product.mp (mem_filter.mp hi).1).1).2.2
  change 256^j*T<x at l
  change x≤256^(i+1)*T at u
  have mono : (256:ℕ)^(i+1)≤256^j := Nat.pow_le_pow_right (by decide) ij
  exact (Nat.not_lt_of_ge (u.trans (Nat.mul_le_mul_right T mono))) l

/-- Every finite bijection with bounded displacement, cross cap three, and
coverage of [s,N] has a finite endpoint bound depending on its shift set. -/
theorem finite_endpoint {A B : Finset ℕ} {f : ℕ → ℕ} {d s N : ℕ}
    (nonempty : A.Nonempty) (im : A.image f=B) (inj : Set.InjOn f A)
    (close : ∀ a∈A,a≤f a+d ∧ f a≤a+d)
    (cap : ∀ n,(cross A B n).card≤3)
    (cover : ∀ n,s≤n → n≤N → ∃ a∈A,∃ b∈B,a+b=n) :
    let q:=(A.image fun x => (f x:ℤ)-(x:ℤ)).card
    N < max (2*(s+d+1)) (576*q^2)*256^(64*q^2+2) := by
  let c (x:ℕ):=(f x:ℤ)-(x:ℤ)
  let q:=(A.image c).card
  change N < max (2*(s+d+1)) (576*q^2)*256^(64*q^2+2)
  let J:=32*q^2+1
  let H:=max (2*(s+d+1)) (576*q^2)
  let T:=H*256^J
  have weakC (z:ℤ) : weak (A.filter fun x => c x=z) := by
    apply shift_weak (f:=f) (t:=z) (filter_subset _ _) _ _ cap
    · intro x hx; exact im ▸ mem_image_of_mem _ (mem_filter.mp hx).1
    · intro x hx; exact (mem_filter.mp hx).2
  have qp : 0<q := card_pos.mpr (nonempty.image c)
  have hp : 0<H := by dsimp [H]; omega
  have tp : 0<T := Nat.mul_pos hp (by positivity)
  have ht : H≤T := Nat.le_mul_of_pos_right _ (by positivity : 0<(256:ℕ)^J)
  have eq : 256^J*T=H*256^(64*q^2+2) := by
    dsimp [T]; rw [show 64*q^2+2=J+J by dsimp [J]; omega,pow_add]; ring
  by_contra! fail
  have top : 256^J*T≤N := by rw [eq]; exact fail
  have each (j : ℕ) (hj : j∈range J) : T≤8*q*(neighbors A c T j).card := by
    have l : j<J := mem_range.mp hj
    have hpow : (256:ℕ)^(j+1)≤256^J := Nat.pow_le_pow_right (by decide) l
    apply one_layer c qp (fun _ yl yr => root_counts cap cover (matches_cut im inj close) yl yr)
    · exact le_trans (le_max_left ..) ht
    · exact Nat.mul_le_mul (le_max_right ..) hpow
    · exact (Nat.mul_le_mul_right T hpow).trans top
  have dis : ((range J : Finset ℕ) : Set ℕ).PairwiseDisjoint (neighbors A c T) := by
    intro i hi j hj ne
    rcases lt_or_gt_of_ne ne with l|l
    · exact layers_disjoint A c T l
    · exact (layers_disjoint A c T l).symm
  have sub : (range J).biUnion (neighbors A c T) ⊆ nearPairs A c T := by
    intro p hp
    obtain ⟨j,_,h⟩:=mem_biUnion.mp hp
    exact neighbors_inside A c tp j h
  have total:= (card_le_card sub).trans (near_bound A c T weakC)
  rw [card_biUnion dis] at total
  change ∑ j∈range J,(neighbors A c T j).card≤4*q*T at total
  let count:=∑ j∈range J,(neighbors A c T j).card
  have lower : J*T≤8*q*count := by simpa [count,Finset.mul_sum] using sum_le_sum each
  have upper:=Nat.mul_le_mul_left (8*q) total
  change 8*q*count≤8*q*(4*q*T) at upper
  have absurd := lower.trans upper
  dsimp [J] at absurd
  nlinarith

theorem number_of_shifts {A : Finset ℕ} {f : ℕ → ℕ} {d : ℕ}
    (close : ∀ a∈A,a≤f a+d ∧ f a≤a+d) :
    (A.image fun x => (f x:ℤ)-(x:ℤ)).card≤2*d+1 := by
  have sub : (A.image fun x => (f x:ℤ)-(x:ℤ))⊆Icc (-(d:ℤ)) d := by
    intro t ht
    obtain ⟨a,ha,rfl⟩:=mem_image.mp ht
    obtain ⟨h1,h2⟩:=close a ha
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have n : (Icc (-(d:ℤ)) d).card=2*d+1 := by rw [Int.card_Icc]; omega
  exact (card_le_card sub).trans n.le

theorem width_endpoint {A B : Finset ℕ} {f : ℕ → ℕ} {d s N : ℕ}
    (nonempty : A.Nonempty) (im : A.image f=B) (inj : Set.InjOn f A)
    (close : ∀ a∈A,a≤f a+d ∧ f a≤a+d)
    (cap : ∀ n,(cross A B n).card≤3)
    (cover : ∀ n,s≤n → n≤N → ∃ a∈A,∃ b∈B,a+b=n) :
    N < max (2*(s+d+1)) (576*(2*d+1)^2)*256^(64*(2*d+1)^2+2) := by
  have bound:=finite_endpoint nonempty im inj close cap cover
  have count:=number_of_shifts close
  exact lt_of_lt_of_le bound (by gcongr)


/-- In strictly increasing sequences every representation of n has both indices ≤ n. -/
def seqReps (a b : ℕ → ℕ) (n : ℕ) := (range (n+1) ×ˢ range (n+1)).filter
  fun p => a p.1+b p.2=n

/-- Keep all pairs for which at least one endpoint is ≤ X. The partner is
allowed to exceed X; both sides of a representation of a sum ≤ X survive. -/
theorem sequence_endpoint {a b : ℕ→ℕ} (ma : StrictMono a) (mb : StrictMono b)
    {s X d : ℕ} (sx : s≤X) (cover : ∀ n,s≤n → ∃ i j,a i+b j=n)
    (cap : ∀ n,(seqReps a b n).card≤3)
    (localWidth : ∀ i,min (a i) (b i)≤X → a i≤b i+d ∧ b i≤a i+d) :
    X < max (2*(s+d+1)) (576*(2*d+1)^2)*256^(64*(2*d+1)^2+2) := by
  classical
  let I:=(range (X+1)).filter fun i => min (a i) (b i)≤X
  let A:=I.image a
  let B:=I.image b
  let f (x:ℕ):=b (Function.invFun a x)
  have fa (i:ℕ) : f (a i)=b i := congrArg b (Function.leftInverse_invFun ma.injective i)
  have memI (i:ℕ) (h : a i≤X ∨ b i≤X) : i∈I := by
    have ia : i≤a i := ma.id_le i
    have ib : i≤b i := mb.id_le i
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  have finiteCover (n:ℕ) (sn : s≤n) (nx : n≤X) : ∃ x∈A,∃ y∈B,x+y=n := by
    obtain ⟨i,j,h⟩:=cover n sn
    exact ⟨a i,mem_image_of_mem _ (memI i (Or.inl (by omega))),b j,
      mem_image_of_mem _ (memI j (Or.inr (by omega))),h⟩
  obtain ⟨x,hx,_,_,_⟩:=finiteCover X sx le_rfl
  have im : A.image f=B := by
    ext y
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩:=mem_image.mp h
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
      rw [fa]; exact mem_image_of_mem _ hi
    · intro h
      obtain ⟨i,hi,rfl⟩:=mem_image.mp h
      exact mem_image.mpr ⟨a i,mem_image_of_mem _ hi,fa i⟩
  have inj : Set.InjOn f A := by
    intro x hx y hy eq
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    obtain ⟨j,_,rfl⟩:=mem_image.mp hy
    rw [fa,fa] at eq
    exact congrArg a (mb.injective eq)
  have close (x:ℕ) (hx : x∈A) : x≤f x+d ∧ f x≤x+d := by
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    rw [fa]; exact localWidth i (mem_filter.mp hi).2
  have cap' (n:ℕ) : (cross A B n).card≤3 := by
    apply le_trans _ (cap n)
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => (Function.invFun a p.1,Function.invFun b p.2))
    · rintro ⟨x,y⟩ hp
      obtain ⟨hx,hy,h⟩:=mem_cross.mp hp
      obtain ⟨i,_,rfl⟩:=mem_image.mp hx
      obtain ⟨j,_,rfl⟩:=mem_image.mp hy
      dsimp
      rw [Function.leftInverse_invFun ma.injective i,Function.leftInverse_invFun mb.injective j]
      have ia : i≤a i := ma.id_le i
      have jb : j≤b j := mb.id_le j
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,h⟩
    · rintro ⟨x,y⟩ hp ⟨u,v⟩ hq eq
      obtain ⟨hx,hy,_⟩:=mem_cross.mp hp
      obtain ⟨hu,hv,_⟩:=mem_cross.mp hq
      obtain ⟨i,_,rfl⟩:=mem_image.mp hx
      obtain ⟨j,_,rfl⟩:=mem_image.mp hy
      obtain ⟨k,_,rfl⟩:=mem_image.mp hu
      obtain ⟨l,_,rfl⟩:=mem_image.mp hv
      have hi:=congrArg Prod.fst eq
      have hj:=congrArg Prod.snd eq
      change Function.invFun a (a i)=Function.invFun a (a k) at hi
      change Function.invFun b (b j)=Function.invFun b (b l) at hj
      rw [Function.leftInverse_invFun ma.injective i,Function.leftInverse_invFun ma.injective k] at hi
      rw [Function.leftInverse_invFun mb.injective j,Function.leftInverse_invFun mb.injective l] at hj
      rw [hi,hj]
  exact width_endpoint ⟨x,hx⟩ im inj close cap' finiteCover

theorem no_bounded_width {a b : ℕ→ℕ} (ma : StrictMono a) (mb : StrictMono b) {s : ℕ}
    (cover : ∀ n,s≤n → ∃ i j,a i+b j=n) (cap : ∀ n,(seqReps a b n).card≤3) (d : ℕ) :
    ∃ i,a i>b i+d ∨ b i>a i+d := by
  by_contra! h
  let X:=max (2*(s+d+1)) (576*(2*d+1)^2)*256^(64*(2*d+1)^2+2)
  have lhs : s≤X := le_trans (by omega : s≤2*(s+d+1))
    (le_trans (le_max_left ..) (Nat.le_mul_of_pos_right _ (by positivity)))
  have absurd:=sequence_endpoint ma mb lhs cover cap (fun i _ => h i)
  exact (lt_irrefl X) absurd


def observedWidth (a b : ℕ→ℕ) (X : ℕ) :=
  ((range (X+1)).filter fun i => min (a i) (b i)≤X).sup
    (fun i => max (a i-b i) (b i-a i))

set_option maxRecDepth 8192 in
theorem simplify_endpoint (s d : ℕ) :
    max (2*(s+d+1)) (576*(2*d+1)^2)*256^(64*(2*d+1)^2+2) ≤
      2304*(s+1)*256^(259*(d+1)^2) := by
  have h1 : 2*(s+d+1)≤2304*(s+1)*(d+1)^2 := by
    calc
      _ ≤ 2*(s+1)*(d+1) := by nlinarith
      _ ≤ _ := by gcongr <;> nlinarith
  have h2 : 576*(2*d+1)^2≤2304*(s+1)*(d+1)^2 := by
    calc
      _ ≤ 2304*(d+1)^2 := by nlinarith
      _ ≤ _ := by gcongr; nlinarith
  have q : 64*(2*d+1)^2+2≤258*(d+1)^2 := by nlinarith
  have p : (d+1)^2≤256^((d+1)^2) := (Nat.lt_pow_self (show 1<(256:ℕ) by decide)).le
  calc
    _ ≤ (2304*(s+1)*(d+1)^2)*256^(258*(d+1)^2) :=
      Nat.mul_le_mul (max_le h1 h2) (Nat.pow_le_pow_right (by decide) q)
    _ ≤ (2304*(s+1)*256^((d+1)^2))*256^(258*(d+1)^2) := by gcongr
    _ = _ := by rw [mul_assoc,←pow_add,show (d+1)^2+258*(d+1)^2=259*(d+1)^2 by omega]

set_option maxRecDepth 8192 in
theorem log_width {a b : ℕ→ℕ} (ma : StrictMono a) (mb : StrictMono b)
    {s X : ℕ} (sx : s≤X) (positive : 0<X) (cover : ∀ n,s≤n → ∃ i j,a i+b j=n)
    (cap : ∀ n,(seqReps a b n).card≤3) :
    Real.log X < Real.log (2304*((s:ℝ)+1)) +
      259*((observedWidth a b X:ℝ)+1)^2*Real.log 256 := by
  let d:=observedWidth a b X
  have localWidth (i : ℕ) (h : min (a i) (b i)≤X) : a i≤b i+d ∧ b i≤a i+d := by
    have ia : i≤a i := ma.id_le i
    have ib : i≤b i := mb.id_le i
    have hi : i∈(range (X+1)).filter (fun j => min (a j) (b j)≤X) :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
    have mx : max (a i-b i) (b i-a i)≤d := Finset.le_sup (f:=fun j => max (a j-b j) (b j-a j)) hi
    omega
  have bound:=(sequence_endpoint ma mb sx cover cap localWidth).trans_le (simplify_endpoint s d)
  have br : (X:ℝ)<2304*((s:ℝ)+1)*(256:ℝ)^(259*(d+1)^2) := by exact_mod_cast bound
  have log:=Real.log_lt_log (by exact_mod_cast positive) br
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at log
  push_cast at log
  exact log

#print axioms finite_endpoint
#print axioms width_endpoint
#print axioms sequence_endpoint
#print axioms no_bounded_width
#print axioms log_width
end FiniteShifts
