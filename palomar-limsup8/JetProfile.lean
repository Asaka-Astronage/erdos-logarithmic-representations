module

public import EnergySeries
public import PowerLimit
public import BinomialProfile
public import OrderedPairs

@[expose] public section

open ET749 ETJets ETDisc ETHardy ETEnergy ETMean ETPower Finset Filter Set
open scoped Topology
noncomputable section
namespace ETJetProfile
variable {Ω : Type*} [TopologicalSpace Ω]

def squareWave (a : ℕ → Wave Ω) (n : ℕ) := ∑ p ∈ antidiagonal n, a p.1*a p.2
lemma squareWave_apply (a : ℕ → Wave Ω) (n : ℕ) (y : Ω) :
    squareWave a n y = convolution (fun i ↦ a i y) (fun i ↦ a i y) n := by
  simp [squareWave,ETHardy.convolution]

lemma equal_square (a : ℕ → Wave Ω) {k : ℕ} (hk : k≤32) :
    weighted (products a) (wTerms k) = squareWave a k := by
  ext y : 1
  exact (weighted_value a k hk y).trans (squareWave_apply a k y).symm

def circM (G : Family Ω) (x : ℝ) (m : ℕ) : Test Ω :=
  if h : 0≤x ∧ x<1 then G.meanPower (Real.sqrt x) (Real.sqrt_nonneg _) (by
    rw [Real.sqrt_lt' (by norm_num)]; simpa using h.2) m else 0
lemma circ_at (G : Family Ω) {x : ℝ} (h₀ : 0≤x) (h : x<1) (m : ℕ) :
    circM G x m = G.meanPower (Real.sqrt x) (Real.sqrt_nonneg _) (by rw [Real.sqrt_lt' (by norm_num)]; simpa using h) m :=
  dif_pos ⟨h₀,h⟩

lemma wave_series (G : Family Ω) (S : State Ω) {x : ℝ} (hx : 0<x) (hx' : x<1) (m : ℕ)
    (a : ℕ → Wave Ω) (h : ∀ r, ∀ h₀ : 0<r, ∀ h' : r<1, ∀ y,
      HasSum (fun i ↦ ‖a i y‖^2*r^i) (circM G r m y)) :
    HasSum (fun i ↦ S.inner (a i) (a i)*x^i) (S.E (circM G x m)) := by
  let R := (x+1)/2
  have hR : x<R := by dsimp [R]; linarith
  have hR' : R<1 := by dsimp [R]; linarith
  apply state_series S (fun i ↦ pairing (a i) (a i)) _ (circM G R m) hx hR
  · intro i y; rw [diag_norm]; positivity
  · intro y; simpa only [diag_norm] using h x hx hx' y
  · intro y; simpa only [diag_norm] using h R (hx.trans hR) hR' y

lemma first_series (G : Family Ω) (S : State Ω) {x : ℝ} (hx : 0<x) (hx' : x<1) :
    HasSum (fun n ↦ S.inner (G.coef n) (G.coef n)*x^n) (S.E (circM G x 1)) :=
  wave_series G S hx hx' 1 G.coef (fun r h₀ h' y ↦ by
    rw [circ_at G h₀.le h']
    simpa only [Real.sq_sqrt h₀.le] using
      G.spectral y (Real.sqrt_nonneg r) ((Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).mpr (by simpa using h')))
lemma second_series (G : Family Ω) (S : State Ω) {x : ℝ} (hx : 0<x) (hx' : x<1) :
    HasSum (fun n ↦ S.inner (squareWave G.coef n) (squareWave G.coef n)*x^n) (S.E (circM G x 2)) :=
  wave_series G S hx hx' 2 (squareWave G.coef) (fun r h₀ h' y ↦ by
    rw [circ_at G h₀.le h']
    simpa only [squareWave_apply,Real.sq_sqrt h₀.le] using
      G.square_spectral y (Real.sqrt_nonneg r) ((Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).mpr (by simpa using h')))

lemma first_limits (G : Family Ω) (S : ℕ → State Ω) (u : ℝ)
    (h : ∀ x, 0<x → x<1 → Tendsto (fun k ↦ (S k).E (circM G x 1)) (↑UF : Filter ℕ) (𝓝 (u/(1-x)^(1/2:ℝ)))) (i : ℕ) :
    Tendsto (fun k ↦ (S k).inner (G.coef i) (G.coef i)) (↑UF : Filter ℕ) (𝓝 (u*bern i)) := by
  apply coefficient_limits _ (fun k x ↦ (S k).E (circM G x 1)) (fun n ↦ u*bern n) _ (fun k n ↦ (S k).energy _)
    (fun k _ hx hx' ↦ first_series G (S k) hx hx') h _ i
  intro x hx hx'
  have ht := (bern_series (x:=x) (by simpa [abs_of_pos hx] using hx')).mul_left u
  simpa [mul_assoc,div_eq_mul_inv] using ht

lemma second_limits (G : Family Ω) (S : ℕ → State Ω) (q : ℝ)
    (h : ∀ x, 0<x → x<1 → Tendsto (fun k ↦ (S k).E (circM G x 2)) (↑UF : Filter ℕ) (𝓝 (q/(1-x)))) (i : ℕ) :
    Tendsto (fun k ↦ (S k).inner (squareWave G.coef i) (squareWave G.coef i)) (↑UF : Filter ℕ) (𝓝 q) := by
  apply coefficient_limits _ (fun k x ↦ (S k).E (circM G x 2)) (fun _ ↦ q) _ (fun k n ↦ (S k).energy _)
    (fun k _ hx hx' ↦ second_series G (S k) hx hx') h _ i
  intro x hx hx'
  simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hx.le hx').mul_left q

end ETJetProfile
