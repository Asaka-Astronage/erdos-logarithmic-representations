module

public import TraceSum
public import JetProfile

@[expose] public section
open ET749 ETJets ETEnergy ETDisc ETHardy ETPower ETTrace ETJetProfile ETMean Filter
open scoped Topology
noncomputable section
namespace ETNoLaw
variable {Ω : Type*} [TopologicalSpace Ω]

lemma positive_square (G : Family Ω) (S : ℕ → State Ω) {u q : ℝ} (hu : 0<u)
    (h₁ : Tendsto (fun k ↦ (S k).inner (G.coef 0) (G.coef 0)) (↑UF : Filter ℕ) (𝓝 u))
    (h₂ : Tendsto (fun k ↦ (S k).inner (squareWave G.coef 0) (squareWave G.coef 0)) (↑UF : Filter ℕ) (𝓝 q)) :
    0<q := by
  apply (sq_pos_of_pos hu).trans_le
  apply le_of_tendsto_of_tendsto' (h₁.pow 2) h₂
  intro k
  let f := mixed G.coef (0,0)
  have h₁' : (S k).inner f 1=(S k).inner (G.coef 0) (G.coef 0) := congrArg (S k).E (mixed_diagonal ..)
  have h₂' : (S k).inner f f=(S k).inner (squareWave G.coef 0) (squareWave G.coef 0) := by
    apply congrArg (S k).E
    ext x
    rw [diag_norm,diag_norm,squareWave_apply]
    simp [f,mixed,ETHardy.convolution,norm_mul]
  simpa only [h₁',h₂'] using (S k).sub_variance f

theorem no_disc_profile (G : Family Ω) (S : ℕ → State Ω) (u q : ℝ) (hu : 0<u) (hgap : q<(134:ℝ)/125*u^2)
    (h₁ : ∀ x, 0<x → x<1 → Tendsto (fun k ↦ (S k).E (circM G x 1)) (↑UF : Filter ℕ) (𝓝 (u/(1-x)^(1/2:ℝ))))
    (h₂ : ∀ x, 0<x → x<1 → Tendsto (fun k ↦ (S k).E (circM G x 2)) (↑UF : Filter ℕ) (𝓝 (q/(1-x)))) :
    False := by
  let l : Filter ℕ := UF
  let F := G.meanPower radius radius_pos.le radius_lt 2
  have qpos := positive_square G S hu (by simpa [bern,Nat.centralBinom] using first_limits G S u h₁ 0)
    (second_limits G S q h₂ 0)
  have hF : Tendsto (fun k ↦ (S k).E F) l (𝓝 (32*q)) := by
    have h := h₂ rho rho_pos (by norm_num [rho])
    rw [circ_at G rho_pos.le (by norm_num [rho])] at h
    change Tendsto (fun k ↦ (S k).E F) l (𝓝 (q/(1-rho))) at h
    rw [show q/(1-rho)=32*q by norm_num [rho]; ring] at h
    exact h
  let s := (squareN:ℝ)/q
  have hC : (squareN:ℝ)=(134:ℝ)/125*(unitN:ℝ)^2 := by norm_num [squareN,unitN]
  have hCpos : (0:ℝ)<(squareN:ℝ) := by rw [hC]; positivity [unit_pos]
  have hs : 0<s := div_pos hCpos qpos
  have he : s*q=(squareN:ℝ) := div_mul_cancel₀ _ qpos.ne'
  have hc : 1 ≤ s*(u/(unitN:ℝ))^2 := by
    rw [show s*(u/(unitN:ℝ))^2 = ((134:ℝ)/125*u^2)/q by
      dsimp [s]; rw [hC]; field_simp [unit_pos.ne',qpos.ne']]
    exact (one_le_div qpos).mpr hgap.le
  let X k := raw (S k) G.coef
  let P (p v : Pt) := ETMean.limU (fun k ↦ X k p v)
  have Lp (p v : Pt) (hm : p.1+p.2=v.1+v.2) (hd : p.1+p.2 ≤ 32) :
      Tendsto (fun k ↦ X k p v) l (𝓝 (P p v)) := by
    have hbd := (hF.const_mul ((rho^32)⁻¹)).eventually_lt_const
      (show (rho^32)⁻¹*(32*q)<(rho^32)⁻¹*(32*q)+1 by linarith)
    exact uf_limit (hbd.mono fun k hk ↦ (entry_bound (S k) G p v hd (hm ▸ hd)).trans hk.le)
  apply forbid_law S (fun _ ↦ G.coef) P s (u/(unitN:ℝ)) hs hc Lp
  · intro i hi
    convert first_limits G S u h₁ i using 2
    rw [bern_ci hi]; ring
  · intro p v hm hd
    have h := le_of_tendsto_of_tendsto' (Lp p v hm hd).abs (hF.const_mul ((rho^32)⁻¹))
      (fun k ↦ entry_bound (S k) G p v hd (hm ▸ hd))
    rw [abs_mul,abs_of_pos hs]
    apply (mul_le_mul_of_nonneg_left h hs.le).trans
    rw [show s*((rho^32)⁻¹*(32*q))=(rho^32)⁻¹*32*(s*q) by ring,he]
    norm_num [rho,squareN,entryBound,unitN]
  · intro k hk
    rw [← he,equal_square _ hk]
    exact (second_limits G S q h₂ k).const_mul s
  · have h := le_of_tendsto_of_tendsto' (trace_limit X P Lp) (hF.const_mul (32^32)) (fun k ↦ state_trace (S k) G)
    apply (mul_le_mul_of_nonneg_left h hs.le).trans
    rw [show s*(32^32*(32*q))=s*q*32*32^32 by ring,he]
    push_cast; norm_num

#print axioms no_disc_profile
end ETNoLaw
