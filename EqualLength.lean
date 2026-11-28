import Mathlib

/-! The equal-length question for Kalmykov–Karp's shifted gamma series. -/
namespace EqualLength

noncomputable section
open Finset

def elementary {r : ℕ} (v : Fin r → ℝ) (j : ℕ) : ℝ :=
  ∑ S ∈ (univ : Finset (Fin r)).powersetCard j, ∏ i ∈ S, v i

def admissible {r : ℕ} (a b : Fin r → ℝ) : Prop :=
  (∀ i, 0 < a i ∧ 0 < b i) ∧ ∀ j, j < r →
    elementary b (j+1) / elementary a (j+1) ≤ elementary b j / elementary a j

def kernel {r : ℕ} (a b : Fin r → ℝ) (s : ℝ) : ℝ :=
  ∏ i, Real.Gamma (s + a i) / Real.Gamma (s + b i)

def value {r : ℕ} (a b : Fin r → ℝ) (s x : ℝ) : ℝ :=
  ∑' k : ℕ, kernel a b (s+k) * x^k / k.factorial

def expansion {r : ℕ} (a b : Fin r → ℝ) (s : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun k => kernel a b (s+k) / k.factorial)

def turanian {r : ℕ} (a b : Fin r → ℝ) (u α β : ℝ) : PowerSeries ℝ :=
  expansion a b (u+α) * expansion a b (u+β) - expansion a b u * expansion a b (u+α+β)

def deltaCoeff {r : ℕ} (a b : Fin r → ℝ) (u α β : ℝ) (d : ℕ) : ℝ :=
  ∑ k ∈ range (d+1),
    (kernel a b (u+α+k) * kernel a b (u+β+((d-k : ℕ) : ℝ)) -
     kernel a b (u+k) * kernel a b (u+α+β+((d-k : ℕ) : ℝ))) /
    ((k.factorial : ℝ) * (d-k).factorial)

theorem coeff_turanian {r : ℕ} (a b : Fin r → ℝ) (u α β : ℝ) (d : ℕ) :
    PowerSeries.coeff d (turanian a b u α β) = deltaCoeff a b u α β d := by
  simp only [turanian, map_sub, PowerSeries.coeff_mul, expansion, PowerSeries.coeff_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← sum_sub_distrib, deltaCoeff]
  apply sum_congr rfl
  intro k _
  ring

def coefficientClaim : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (a b : Fin r → ℝ), admissible a b →
    ∀ (u α β : ℝ), 1 ≤ u → 0 ≤ α → 0 ≤ β → α ≤ β+1 →
    ∀ d : ℕ, 0 ≤ PowerSeries.coeff d (turanian a b u α β)

def shiftClaim : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (a b : Fin r → ℝ), admissible a b →
    ∀ (u α β x : ℝ), 1 ≤ u → 0 ≤ α → 0 ≤ β → 0 ≤ x →
      value a b u x * value a b (u+α+β) x ≤
        value a b (u+α) x * value a b (u+β) x

private theorem elementary_const (r j : ℕ) (c : ℝ) :
    elementary (fun _ : Fin r => c) j = (r.choose j : ℝ) * c^j := by
  unfold elementary
  calc
    _ = ∑ _S ∈ (univ : Finset (Fin r)).powersetCard j, c^j := by
      apply sum_congr rfl
      intro S hS
      rw [prod_const, (mem_powersetCard.mp hS).2]
    _ = _ := by simp [card_powersetCard]

theorem witness_admissible (r : ℕ) :
    admissible (fun _ : Fin r => 2) (fun _ => 1) := by
  refine ⟨fun _ => ⟨by norm_num, by norm_num⟩, ?_⟩
  intro j hj
  have ratio (k : ℕ) (hk : k ≤ r) :
      elementary (fun _ : Fin r => 1) k / elementary (fun _ : Fin r => 2) k =
        1 / (2:ℝ)^k := by
    have hc : (r.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    simp only [elementary_const, one_pow, mul_one]
    field_simp
  rw [ratio _ hj, ratio _ hj.le]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

private def term (r : ℕ) (y t : ℝ) (k : ℕ) : ℝ :=
  ((y+k)*t^k)^r / k.factorial

private def series (r : ℕ) (y t : ℝ) : ℝ := ∑' k, term r y t k

private theorem witness_kernel (r : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    kernel (fun _ : Fin r => 2) (fun _ => 1) s = (s+1)^r := by
  have hp : 0 < s+1 := by linarith
  have hg : Real.Gamma (s+2) / Real.Gamma (s+1) = s+1 := by
    rw [show s+2 = (s+1)+1 by ring, Real.Gamma_add_one hp.ne']
    exact mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hp).ne'
  simp only [kernel, hg, prod_const, card_univ, Fintype.card_fin]

private theorem reduce_value (r : ℕ) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    value (fun _ : Fin r => 2) (fun _ => 1) s (t^r) = series r (s+1) t := by
  unfold value series
  apply tsum_congr
  intro k
  simp only [witness_kernel r (show 0 ≤ s+k by positivity), term, mul_pow]
  rw [show s+1+(k:ℝ) = s+k+1 by ring, ← pow_mul, ← pow_mul, Nat.mul_comm r k]

private theorem peak {m z : ℝ} (hm : 0 < m) (hz : m ≤ z) (k : ℕ) :
    (z+k)*(m/(m+1))^k ≤ z := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : (z+(k:ℝ)+1)*(m/(m+1)) ≤ z+k := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [show 0 ≤ (k:ℝ) by positivity]
    simp only [Nat.cast_succ, pow_succ]
    calc
      _ = ((z+k+1)*(m/(m+1))) * (m/(m+1))^k := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right step (by positivity)).trans ih

private theorem bounds (r : ℕ) {m y z : ℝ} (hm : 0 < m) (hy : 0 ≤ y)
    (hyz : y ≤ z) (hmz : m ≤ z) :
    Summable (term r y (m/(m+1))) ∧ series r y (m/(m+1)) ≤ z^r * Real.exp 1 := by
  have hsum : HasSum (fun k : ℕ => z^r / (k.factorial:ℝ)) (z^r * Real.exp 1) := by
    simpa [Real.exp_eq_exp_ℝ, div_eq_mul_inv] using
      (NormedSpace.expSeries_div_hasSum_exp (1:ℝ)).mul_left (z^r)
  have hnon (k : ℕ) : 0 ≤ term r y (m/(m+1)) k := by unfold term; positivity
  have hmajor (k : ℕ) : term r y (m/(m+1)) k ≤ z^r / (k.factorial:ℝ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ ≤ (z+(k:ℝ))*(m/(m+1))^k := by gcongr
      _ ≤ z := peak hm hmz k
  have h := Summable.of_nonneg_of_le hnon hmajor hsum.summable
  exact ⟨h, hsum.tsum_eq ▸ h.tsum_le_tsum hmajor hsum.summable⟩

private theorem series_failure (r : ℕ) {m B : ℝ} (hm : 1 ≤ m)
    (hmiddle : series r m (m/(m+1)) ≤ B*m^r)
    (hgap : B^2 < (1+1/(4*m*(m+1)))^r) :
    series r m (m/(m+1)) ^ 2 <
      series r (m-1/2) (m/(m+1)) * series r (m+1/2) (m/(m+1)) := by
  have hm0 : 0 < m := by linarith
  let t := m/(m+1)
  have ht : 0 < t := by dsimp [t]; positivity
  have hnon (y : ℝ) (hy : 0 ≤ y) (k : ℕ) : 0 ≤ term r y t k := by
    unfold term; positivity
  have hleft := (bounds r hm0 (show 0 ≤ m-1/2 by linarith)
    (show m-1/2 ≤ m by linarith) le_rfl).1
  have hright := (bounds r hm0 (show 0 ≤ m+1/2 by linarith)
    le_rfl (show m ≤ m+1/2 by linarith)).1
  have hl : ((m+1/2)*t)^r ≤ series r (m-1/2) t := by
    calc
      _ = term r (m-1/2) t 1 := by simp [term]; ring_nf
      _ ≤ _ := hleft.le_tsum 1 (fun j _ => hnon _ (by linarith) j)
  have hr : (m+1/2)^r ≤ series r (m+1/2) t := by
    simpa [term, series, t] using hright.le_tsum 0 (fun j _ => hnon _ (by linarith) j)
  have lower := mul_le_mul hl hr (by positivity)
    (tsum_nonneg (hnon (m-1/2) (by linarith)) : 0 ≤ series r (m-1/2) t)
  have middle_non : 0 ≤ series r m t := tsum_nonneg (hnon m hm0.le)
  have alg : ((1+1/(4*m*(m+1))) * (m*m)) = ((m+1/2)*t)*(m+1/2) := by
    dsimp [t]; field_simp; ring
  have strict := mul_lt_mul_of_pos_right hgap (show 0 < (m*m)^r by positivity)
  rw [← mul_pow, alg] at strict
  simp only [mul_pow] at strict lower
  calc
    _ ≤ (B*m^r)^2 := pow_le_pow_left₀ middle_non hmiddle 2
    _ = B^2*(m^r*m^r) := by ring
    _ < _ := strict.trans_le lower

theorem failure_at_shift (r : ℕ) {u : ℝ} (hu : 1 ≤ u)
    (hgap : 9 < (1+1/(4*(u+3/2)*((u+3/2)+1)))^r) :
    let f := value (fun _ : Fin r => 2) (fun _ => 1)
    let x := ((u+3/2)/((u+3/2)+1))^r
    f (u+1/2) x ^ 2 < f u x * f (u+1) x := by
  dsimp only
  rw [reduce_value r (by linarith : 0 ≤ u+1/2), reduce_value r (by linarith : 0 ≤ u),
    reduce_value r (by linarith : 0 ≤ u+1)]
  let m := u+3/2
  have hm : 0 < m := by dsimp [m]; linarith
  have hmiddle := (bounds r hm hm.le le_rfl le_rfl).2
  have h3 : series r m (m/(m+1)) ≤ 3*m^r := hmiddle.trans (by
    rw [mul_comm (3:ℝ)]
    exact mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (pow_nonneg hm.le r))
  have h := series_failure r (show 1 ≤ m by dsimp [m]; linarith) h3
    (by simpa only [show (3:ℝ)^2 = 9 by norm_num] using hgap)
  dsimp [m] at h
  convert h using 1 <;> ring_nf

theorem eventually_at_every_shift {u : ℝ} (hu : 1 ≤ u) :
    ∃ N : ℕ, ∀ r ≥ N,
      let f := value (fun _ : Fin r => 2) (fun _ => 1)
      let x := ((u+3/2)/((u+3/2)+1))^r
      f (u+1/2) x ^ 2 < f u x * f (u+1) x := by
  let B := 1+1/(4*(u+3/2)*((u+3/2)+1))
  have hu0 : 0 < u := by linarith
  have hB : 1 < B := by
    dsimp [B]
    linarith [show 0 < 1/(4*(u+3/2)*((u+3/2)+1)) by positivity]
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (9:ℝ) hB
  exact ⟨N, fun r hr => failure_at_shift r hu
    (hN.trans_le (pow_le_pow_right₀ hB.le hr))⟩

private theorem crossover_bound (r : ℕ) :
    series r (5/2) (5/7) ≤ (2+(45/49:ℝ)^r)*(5/2:ℝ)^r := by
  let C := ((5/2:ℝ)*(45/49))^r
  let g := fun k : ℕ => C/(k.factorial:ℝ)
  have hg : HasSum g (C * Real.exp 1) := by
    simpa [g, Real.exp_eq_exp_ℝ, div_eq_mul_inv] using
      (NormedSpace.expSeries_div_hasSum_exp (1:ℝ)).mul_left C
  let f := term r (5/2) (5/7)
  have hf : Summable f := by
    simpa only [show (5/2:ℝ)/(5/2+1) = 5/7 by norm_num] using
      (bounds r (m := 5/2) (y := 5/2) (z := 5/2) (by norm_num) (by norm_num) le_rfl le_rfl).1
  have htail (k : ℕ) : f (k+2) ≤ g (k+2) := by
    have hp := peak (m := 5/2) (z := 9/2) (by norm_num) (by norm_num) k
    norm_num at hp
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ = (((9/2:ℝ)+k)*(5/7)^k)*(5/7)^2 := by push_cast; rw [pow_add]; ring
      _ ≤ (9/2:ℝ)*(5/7)^2 := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = _ := by norm_num
  have ht := ((summable_nat_add_iff 2).2 hf).tsum_le_tsum htail
    ((summable_nat_add_iff 2).2 hg.summable)
  have sf := hf.sum_add_tsum_nat_add 2
  have sg := hg.summable.sum_add_tsum_nat_add 2
  have pf : ∑ k ∈ range 2, f k = 2*(5/2:ℝ)^r := by
    simp [sum_range_succ, f, term]; ring_nf
  have pg : ∑ k ∈ range 2, g k = 2*C := by simp [sum_range_succ, g]; ring
  rw [pf] at sf
  rw [pg, hg.tsum_eq] at sg
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have h3 := mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hC
  change (∑' k, f k) ≤ _
  have hb : (∑' k, f k) ≤ 2*(5/2:ℝ)^r + C := by linarith
  apply hb.trans_eq
  dsimp [C]; rw [mul_pow]; ring

theorem family (r : ℕ) (hr : 50 ≤ r) :
    let f := value (fun _ : Fin r => 2) (fun _ => 1)
    let x := (5/7 : ℝ)^r
    f (3/2) x ^ 2 < f 1 x * f 2 x := by
  have hR : (45/49:ℝ)^r ≤ (45/49:ℝ)^50 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
  have hgap : (2+(45/49:ℝ)^r)^2 < (36/35:ℝ)^r := calc
    _ ≤ (2+(45/49:ℝ)^50)^2 := by gcongr
    _ < (36/35:ℝ)^50 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hr
  have h := series_failure r (m := 5/2) (B := 2+(45/49:ℝ)^r) (by norm_num)
    (by simpa only [show (5/2:ℝ)/(5/2+1) = 5/7 by norm_num] using crossover_bound r)
    (by simpa only [show (1+1/(4*(5/2)*((5/2)+1)):ℝ) = 36/35 by norm_num] using hgap)
  dsimp only
  rw [reduce_value r (by norm_num : (0:ℝ) ≤ 3/2), reduce_value r (by norm_num : (0:ℝ) ≤ 1),
    reduce_value r (by norm_num : (0:ℝ) ≤ 2)]
  convert h using 1 <;> norm_num

theorem refutation : ¬ shiftClaim := by
  intro H
  have h := H 50 (by decide) _ _ (witness_admissible 50) 1 (1/2) (1/2)
    ((5/7)^50) (by norm_num) (by norm_num) (by norm_num) (by positivity)
  have bad := family 50 (by decide)
  dsimp only at bad
  rw [show (1:ℝ)+1/2+1/2 = 2 by norm_num, show (1:ℝ)+1/2 = 3/2 by norm_num,
    ← sq] at h
  exact (not_lt_of_ge h) bad

#print axioms refutation
#print axioms eventually_at_every_shift

theorem linear_coefficient (r : ℕ) :
    deltaCoeff (fun _ : Fin r => 2) (fun _ => 1) 1 (1/2) (1/2) 1 =
      2*(35/4:ℝ)^r - 8^r - 9^r := by
  simp (disch := norm_num) only [deltaCoeff, sum_range_succ, sum_range_zero,
    witness_kernel, Nat.factorial_zero, Nat.factorial_one, Nat.cast_zero, Nat.cast_one,
    Nat.sub_self, Nat.sub_zero, add_zero, zero_add, mul_one, div_one]
  rw [show (35/4:ℝ) = (5/2)*(7/2) by norm_num, show (8:ℝ) = 2*4 by norm_num,
    show (9:ℝ) = 3*3 by norm_num]
  simp only [mul_pow]
  ring_nf

private theorem normalized_chord {r n : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (h : (32/35:ℝ)^n + (36/35:ℝ)^n ≤ 2) :
    (32/35:ℝ)^r + (36/35:ℝ)^r ≤ 2 := by
  let S : ℝ → ℝ := fun t => (32/35:ℝ)^t + (36/35:ℝ)^t
  have hconv : ConvexOn ℝ Set.univ S :=
    (convexOn_rpow_left (by norm_num : (0:ℝ) < 32/35)).add
      (convexOn_rpow_left (by norm_num : (0:ℝ) < 36/35))
  let w : ℝ := (r:ℝ) / (n:ℝ)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hw0 : 0 ≤ w := div_nonneg (Nat.cast_nonneg _) hn'.le
  have hw1 : w ≤ 1 := (div_le_one hn').2 (by exact_mod_cast hr)
  have hc := hconv.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (n:ℝ))
    (sub_nonneg.mpr hw1) hw0 (show (1-w)+w = 1 by ring)
  have hpoint : (1-w) • (0:ℝ) + w • (n:ℝ) = (r:ℝ) := by
    simp [smul_eq_mul, w, div_mul_cancel₀ _ hn'.ne']
  rw [hpoint, smul_eq_mul, smul_eq_mul] at hc
  have hzero : S 0 = 2 := by norm_num [S]
  have hend : S (n:ℝ) ≤ 2 := by simpa only [S, Real.rpow_natCast] using h
  have hbound : S (r:ℝ) ≤ 2 := calc
    _ ≤ (1-w)*S 0 + w*S (n:ℝ) := hc
    _ ≤ (1-w)*2 + w*2 := by rw [hzero]; gcongr
    _ = 2 := by ring
  simpa only [S, Real.rpow_natCast] using hbound

theorem negative_linear_coefficient_iff (r : ℕ) :
    deltaCoeff (fun _ : Fin r => 2) (fun _ => 1) 1 (1/2) (1/2) 1 < 0 ↔ 23 ≤ r := by
  have hfactor : 2*(35/4:ℝ)^r - 8^r - 9^r =
      (35/4:ℝ)^r * (2 - ((32/35:ℝ)^r + (36/35:ℝ)^r)) := by
    rw [mul_sub, mul_add, ← mul_pow, ← mul_pow]
    ring_nf
  have hsign := mul_lt_mul_iff_right₀ (b := 2 - ((32/35:ℝ)^r + (36/35:ℝ)^r))
    (c := (0:ℝ)) (show 0 < (35/4:ℝ)^r by positivity)
  rw [mul_zero, sub_neg] at hsign
  rw [linear_coefficient, hfactor, hsign]
  constructor
  · intro h
    by_contra! hr
    have h22 : (32/35:ℝ)^22 + (36/35:ℝ)^22 ≤ 2 := by norm_num
    exact (not_lt_of_ge (normalized_chord (by decide) (show r ≤ 22 by omega) h22)) h
  · intro hr
    by_contra! h
    have h23 := normalized_chord (show 0 < r by omega) hr h
    norm_num at h23

theorem negative_linear_coefficient (r : ℕ) (hr : 23 ≤ r) :
    deltaCoeff (fun _ : Fin r => 2) (fun _ => 1) 1 (1/2) (1/2) 1 < 0 :=
  (negative_linear_coefficient_iff r).2 hr

theorem coefficient_refutation : ¬ coefficientClaim := by
  intro H
  have h := H 23 (by decide) _ _ (witness_admissible 23) 1 (1/2) (1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1
  rw [coeff_turanian] at h
  exact (not_lt_of_ge h) (negative_linear_coefficient 23 (by decide))

#print axioms family
#print axioms negative_linear_coefficient_iff
#print axioms coefficient_refutation
end
end EqualLength
