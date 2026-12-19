import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import IdealNumericAggregate


namespace SunIdeal

def limit : ℕ := 779411
def sign (n : ℕ) : ℤ := if n % 2 = 0 then 1 else -1

theorem sign_eq_pow (n : ℕ) : sign n = (-1 : ℤ)^n := by
  unfold sign
  split
  · rename_i h
    obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero h
    rw [hk,pow_mul]
    norm_num
  · rename_i h
    have hk : n = 2*(n/2)+1 := by omega
    conv_rhs => rw [hk,pow_succ,pow_mul]
    norm_num

def coeff (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ n * Finset.prod n.primeFactors (fun p =>
    let e := n.factorization p
    if p = 2 then (-1 : ℤ) ^ e
    else if p % 8 = 1 ∨ p % 8 = 3 then (-1 : ℤ) ^ e * ((e : ℤ) + 1)
    else if e % 2 = 0 then (-1 : ℤ) ^ (e / 2)
    else 0)


end SunIdeal



open scoped ArithmeticFunction
open ArithmeticFunction

namespace SunIdeal

def chi (n : ℕ) : ℤ :=
  if n % 2 = 0 then 0 else if n % 8 = 1 ∨ n % 8 = 3 then 1 else -1

theorem chi_mul (m n : ℕ) : chi (m*n) = chi m * chi n := by
  unfold chi
  have hm := Nat.mod_lt m (by decide : 0 < 8)
  have hn := Nat.mod_lt n (by decide : 0 < 8)
  have hm2 : m % 2 = (m % 8) % 2 := by omega
  have hn2 : n % 2 = (n % 8) % 2 := by omega
  rw [Nat.mul_mod m n 8, Nat.mul_mod m n 2, hm2, hn2]
  interval_cases m % 8 <;> interval_cases n % 8 <;> norm_num

theorem chi_pow (p k : ℕ) : chi (p^k) = chi p ^ k := by
  induction k with
  | zero => simp [chi]
  | succ k ih => rw [pow_succ, chi_mul, ih, pow_succ]

def chiAF : ArithmeticFunction ℤ := ⟨chi, rfl⟩

theorem chiAF_mult : chiAF.IsMultiplicative :=
  ⟨by rfl, fun _ => chi_mul _ _⟩

def fromPowers (f : ℕ → ℕ → ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod f, rfl⟩

theorem fromPowers_mult (f : ℕ → ℕ → ℤ) : (fromPowers f).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  constructor
  · simp [fromPowers, Nat.factorization_one]
  · intro m n hm hn hcop
    simp only [fromPowers, ArithmeticFunction.coe_mk, ite_eq_right hm, ite_eq_right hn, ite_eq_right (mul_ne_zero hm hn)]
    rw [Nat.factorization_mul_of_coprime hcop, Finsupp.prod_add_index_of_disjoint hcop.disjoint_primeFactors]

theorem fromPowers_pow (f : ℕ → ℕ → ℤ) (hzero : ∀ p, f p 0 = 1)
    (p k : ℕ) (hp : p.Prime) :
    fromPowers f (p^k) = f p k := by
  simp [fromPowers, hp.ne_zero, Nat.Prime.factorization_pow hp, Finsupp.prod_single_index, hzero]

def aPow (p k : ℕ) : ℤ :=
  if p = 2 then (-1)^k
  else if p % 8 = 1 ∨ p % 8 = 3 then (-1)^k * ((k : ℤ)+1)
  else if k % 2 = 0 then (-1)^(k/2)
  else 0

def rPow (p k : ℕ) : ℤ :=
  if p = 2 then 1
  else if p % 8 = 1 ∨ p % 8 = 3 then (k : ℤ)+1
  else if k % 2 = 0 then 1 else 0

def qPow (p k : ℕ) : ℤ := if k % 2 = 0 then rPow p (k/2) else 0

theorem aPow_zero (p : ℕ) : aPow p 0 = 1 := by simp [aPow]
theorem rPow_zero (p : ℕ) : rPow p 0 = 1 := by simp [rPow]
theorem qPow_zero (p : ℕ) : qPow p 0 = 1 := by simp [qPow, rPow_zero]

def aAF : ArithmeticFunction ℤ := fromPowers aPow
def rAF : ArithmeticFunction ℤ := fromPowers rPow
def qAF : ArithmeticFunction ℤ := fromPowers qPow

theorem aAF_mult : aAF.IsMultiplicative := fromPowers_mult _
theorem rAF_mult : rAF.IsMultiplicative := fromPowers_mult _
theorem qAF_mult : qAF.IsMultiplicative := fromPowers_mult _

theorem aAF_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : aAF (p^k) = aPow p k :=
  fromPowers_pow _ aPow_zero _ _ hp
theorem rAF_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : rAF (p^k) = rPow p k :=
  fromPowers_pow _ rPow_zero _ _ hp
theorem qAF_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : qAF (p^k) = qPow p k :=
  fromPowers_pow _ qPow_zero _ _ hp

theorem coeff_eq_aAF (n : ℕ) (hn : n ≠ 0) : coeff n = (-1 : ℤ)^n * aAF n := by
  simp [coeff, aAF, fromPowers, hn, aPow, Finsupp.prod]

theorem alt_sum (k : ℕ) : (∑ j ∈ Finset.range (k+1), (-1 : ℤ)^j) =
    if k % 2 = 0 then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, ← sign_eq_pow]
    unfold sign
    split_ifs <;> omega

theorem rPow_eq_geom {p : ℕ} (hp : p.Prime) (k : ℕ) :
    rPow p k = ∑ j ∈ Finset.range (k+1), chi p ^ j := by
  unfold rPow
  by_cases hp2 : p=2
  · subst p
    simp only [ite_true]
    have hc : chi 2 = 0 := rfl
    rw [hc, Finset.sum_range_succ']
    simp
  · have hpodd := (hp.eq_two_or_odd.resolve_left hp2)
    by_cases hps : p%8=1 ∨ p%8=3
    · simp [hp2, hps, chi, hpodd]
    · rw [show chi p = -1 by simp [chi, hpodd, hps], alt_sum]
      simp [hp2, hps]

theorem rAF_eq_zeta_mul_chi : rAF = (↑(ArithmeticFunction.zeta) : ArithmeticFunction ℤ) * chiAF := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ rAF_mult _
    ((isMultiplicative_zeta.natCast).mul chiAF_mult)).mpr
  intro p k hp
  rw [rAF_pow hp, coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp, rPow_eq_geom hp]
  apply Finset.sum_congr rfl
  intro j hj
  exact (chi_pow p j).symm

end SunIdeal



open ArithmeticFunction
open scoped BigOperators

namespace SunIdeal

def B (k : ℕ) : ℤ := ∑ j ∈ Finset.range (k+1), (-1 : ℤ)^j * ((j : ℤ)+1)

theorem B_even (m : ℕ) : B (2*m) = (m : ℤ)+1 := by
  induction m with
  | zero => norm_num [B]
  | succ m ih =>
    unfold B at *
    rw [show 2*(m+1)+1 = (2*m+1)+2 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2*m+1+1 = 2*(m+1) by omega, pow_mul, pow_succ, pow_mul]
    norm_num
    ring

theorem B_odd (m : ℕ) : B (2*m+1) = -((m : ℤ)+1) := by
  unfold B
  rw [Finset.sum_range_succ, ← B, B_even, pow_succ, pow_mul]
  norm_num
  ring

def convSplit (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k+1), (-1 : ℤ)^j * ((j : ℤ)+1) * ((k : ℤ)-j+1)

theorem convSplit_add_two (k : ℕ) :
    convSplit (k+2) = convSplit k + 2*B k + (-1 : ℤ)^(k+1)*((k : ℤ)+1) := by
  unfold convSplit B
  rw [show k+2+1 = k+1+2 by omega, Finset.sum_range_succ, Finset.sum_range_succ, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have he : (∑ j ∈ Finset.range (k+1),
      (-1 : ℤ)^j*((j:ℤ)+1)*((k:ℤ)+2-j+1)) =
      ∑ j ∈ Finset.range (k+1),
        ((-1:ℤ)^j*((j:ℤ)+1)*((k:ℤ)-j+1) + 2*((-1:ℤ)^j*((j:ℤ)+1))) := by
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he, pow_succ (-1 : ℤ) (k+1)]
  ring

theorem convSplit_even (m : ℕ) : convSplit (2*m) = (m : ℤ)+1 := by
  induction m with
  | zero => norm_num [convSplit]
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+2 by omega, convSplit_add_two, ih, B_even, pow_succ, pow_mul]
    norm_num
    ring

theorem convSplit_odd (m : ℕ) : convSplit (2*m+1) = 0 := by
  induction m with
  | zero => norm_num [convSplit, Finset.sum_range_succ]
  | succ m ih =>
    rw [show 2*(m+1)+1 = (2*m+1)+2 by omega, convSplit_add_two, ih, B_odd,
      show 2*m+1+1 = 2*(m+1) by omega, pow_mul]
    norm_num
    ring

theorem convSplit_formula (k : ℕ) :
    convSplit k = if k % 2 = 0 then ((k/2 : ℕ) : ℤ)+1 else 0 := by
  split
  · rename_i h
    have hk : k = 2*(k/2) := by omega
    conv_lhs => rw [hk]
    exact convSplit_even _
  · rename_i h
    have hk : k = 2*(k/2)+1 := by omega
    conv_lhs => rw [hk]
    exact convSplit_odd _

def evenAlt (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k+1), if j%2=0 then (-1 : ℤ)^(j/2) else 0

theorem evenAlt_even (m : ℕ) :
    evenAlt (2*m) = ∑ j ∈ Finset.range (m+1), (-1 : ℤ)^j := by
  induction m with
  | zero => norm_num [evenAlt]
  | succ m ih =>
    unfold evenAlt at *
    rw [show 2*(m+1)+1 = (2*m+1)+2 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have he : (2*m+1) % 2 ≠ 0 := by omega
    have he' : (2*m+1+1) % 2 = 0 := by omega
    have hd : (2*m+1+1)/2 = m+1 := by omega
    simp only [ite_eq_right he, he', ite_true, hd, add_zero]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]

theorem primePower_convolution (p k : ℕ) :
    (∑ j ∈ Finset.range (k+1), aPow p j * rPow p (k-j)) = qPow p k := by
  by_cases hp : p=2
  · subst p
    simp only [aPow, rPow, qPow, ite_true, mul_one]
    rw [alt_sum]
  · by_cases hps : p%8=1 ∨ p%8=3
    · simp only [aPow, rPow, qPow, ite_eq_right hp, hps, ite_true]
      rw [← convSplit_formula]
      unfold convSplit
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ k := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
      rw [Int.ofNat_sub hj']
    · by_cases hk : k%2=0
      · have hsum : (∑ j ∈ Finset.range (k+1), aPow p j*rPow p (k-j)) = evenAlt k := by
          unfold evenAlt
          apply Finset.sum_congr rfl
          intro j hj
          have hj' : j ≤ k := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
          unfold aPow rPow
          simp only [ite_eq_right hp, ite_eq_right hps]
          split_ifs <;> omega
        have he : k = 2*(k/2) := by omega
        rw [hsum]
        conv_lhs => rw [he]
        rw [evenAlt_even, alt_sum]
        simp [qPow, hk, rPow, hp, hps]
      · rw [show qPow p k = 0 by simp [qPow,hk]]
        apply Finset.sum_eq_zero
        intro j hj
        have hj' : j ≤ k := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
        unfold aPow rPow
        simp only [ite_eq_right hp, ite_eq_right hps]
        split_ifs <;> omega

theorem convolution_eq_qAF : aAF*rAF = qAF := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (aAF_mult.mul rAF_mult) _ qAF_mult).mpr
  intro p k hp
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => aAF x * rAF y), Nat.sum_divisors_prime_pow hp,
    qAF_pow hp]
  rw [← primePower_convolution p k]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ k := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
  have hdiv : p^k / p^j = p^(k-j) := by
    rw [← Nat.pow_sub_mul_pow p hj', Nat.mul_div_cancel _ (pow_pos hp.pos _)]
  rw [hdiv, aAF_pow hp, rAF_pow hp]

end SunIdeal



open ArithmeticFunction
open Finset

namespace SunIdeal

theorem qAF_square (n : ℕ) : qAF (n^2) = rAF n := by
  by_cases hs : n = 0
  · simp [hs]
  unfold qAF rAF fromPowers
  simp only [ArithmeticFunction.coe_mk, pow_ne_zero _ hs, ite_eq_right hs, ite_false]
  rw [Finsupp.prod, Finsupp.prod, Nat.support_factorization, Nat.support_factorization,
    Nat.primeFactors_pow _ (by decide : (2 : ℕ) ≠ 0), Nat.factorization_pow]
  apply prod_congr rfl
  intro p hp
  simp only [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, qPow]
  rw [show 2*n.factorization p % 2 = 0 by omega, show 2*n.factorization p / 2 = n.factorization p by omega]
  simp

theorem qAF_nonsquare (n : ℕ) (hn : ¬ IsSquare n) : qAF n = 0 := by
  by_cases hzero : n = 0
  · simp [hzero]
  by_contra hq
  have heven (p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p % 2 = 0 := by
    by_contra he
    apply hq
    unfold qAF fromPowers
    simp only [ArithmeticFunction.coe_mk, ite_eq_right hzero, Finsupp.prod, Nat.support_factorization]
    exact prod_eq_zero hp (by simp [qPow, he])
  let m := ∏ p ∈ n.primeFactors, p^(n.factorization p/2)
  have hm : m*m=n := by
    unfold m
    rw [← prod_mul_distrib]
    trans ∏ p ∈ n.primeFactors, p^(n.factorization p)
    · apply prod_congr rfl
      intro p hp
      rw [← pow_add]
      congr 1
      have h := heven p hp
      omega
    · exact (Nat.prod_primeFactors_pow_factorization hzero).symm
  exact hn ⟨m,hm.symm⟩

def summatory (f : ArithmeticFunction ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Icc 1 n, f k

theorem summatory_q (n : ℕ) : summatory qAF n = summatory rAF n.sqrt := by
  unfold summatory
  let s := (Icc 1 n).filter (fun k => IsSquare k)
  have hs : (∑ k ∈ Icc 1 n, qAF k) = ∑ k ∈ s, qAF k := by
    symm
    apply sum_filter_of_ne
    intro k hk hne
    by_contra hn
    exact hne (qAF_nonsquare k hn)
  rw [hs]
  symm
  apply sum_nbij (fun k : ℕ => k^2)
  · intro k hk
    have hh := mem_Icc.mp hk
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by nlinarith [hh.1], Nat.le_sqrt'.mp hh.2⟩, ?_⟩
    exact ⟨k, by ring⟩
  · intro i hi j hj h
    nlinarith
  · intro k hk
    obtain ⟨hkn, a, ha⟩ := mem_filter.mp hk
    have ha' : a^2=k := by rw [ha,pow_two]
    refine ⟨a, mem_Icc.mpr ⟨?_, Nat.le_sqrt'.mpr (ha' ▸ (mem_Icc.mp hkn).2)⟩, ha'⟩
    by_contra! h
    have hz : a = 0 := by omega
    have hpos := (mem_Icc.mp hkn).1
    simp [hz] at ha'
    omega
  · intro k hk
    exact (qAF_square k).symm

theorem summatory_convolution (f g : ArithmeticFunction ℤ) (N : ℕ) :
    summatory (f*g) N = ∑ d ∈ Icc 1 N, f d * summatory g (N/d) := by
  unfold summatory
  simp only [ArithmeticFunction.mul_apply, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply sum_nbij (fun x : Sigma (fun _ : ℕ => ℕ × ℕ) =>
    (⟨x.2.1, x.2.2⟩ : Sigma (fun _ : ℕ => ℕ)))
  · intro x hx
    have hs := mem_sigma.mp hx
    have hN := mem_Icc.mp hs.1
    obtain ⟨hp, hzero⟩ := Nat.mem_divisorsAntidiagonal.mp hs.2
    have ha : 0 < x.2.1 := by
      by_contra! h
      have hz : x.2.1 = 0 := by omega
      rw [hz, zero_mul] at hp
      exact hzero hp.symm
    have hb : 0 < x.2.2 := by
      by_contra! h
      have hz : x.2.2 = 0 := by omega
      rw [hz, mul_zero] at hp
      exact hzero hp.symm
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨ha, (Nat.le_of_dvd (by omega) ⟨x.2.2, hp.symm⟩).trans hN.2⟩,
      mem_Icc.mpr ⟨hb, (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm, hp]; exact hN.2)⟩⟩
  · rintro ⟨a, x, y⟩ ha ⟨b, u, v⟩ hb he
    obtain ⟨_, h₁⟩ := mem_sigma.mp ha
    obtain ⟨_, h₂⟩ := mem_sigma.mp hb
    have h₁' := (Nat.mem_divisorsAntidiagonal.mp h₁).1
    have h₂' := (Nat.mem_divisorsAntidiagonal.mp h₂).1
    have hx : x=u := congrArg Sigma.fst he
    have hy : y=v := by cases he; rfl
    subst u
    subst v
    have h : a=b := h₁'.symm.trans h₂'
    subst b
    rfl
  · rintro ⟨x,y⟩ hxy
    have ha := mem_Icc.mp (mem_sigma.mp hxy).1
    have hb := mem_Icc.mp (mem_sigma.mp hxy).2
    change 1 ≤ x ∧ x ≤ N at ha
    change 1 ≤ y ∧ y ≤ N/x at hb
    refine ⟨⟨x*y,x,y⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨by nlinarith [ha.1,hb.1], ?_⟩, ?_⟩, rfl⟩
    · rw [mul_comm]
      exact (Nat.le_div_iff_mul_le (by omega)).mp hb.2
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.mul_ne_zero (by omega) (by omega)⟩
  · rintro ⟨a,x,y⟩ h
    rfl

theorem summatory_recurrence (N : ℕ) (hN : 0 < N) :
    summatory aAF N = summatory rAF N.sqrt -
      ∑ d ∈ Icc 2 N, rAF d * summatory aAF (N/d) := by
  have h := summatory_convolution rAF aAF N
  rw [mul_comm rAF aAF, convolution_eq_qAF, summatory_q] at h
  have hs : Icc 1 N = insert 1 (Icc 2 N) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  rw [hs, sum_insert (by simp), rAF_mult.map_one, one_mul, Nat.div_one] at h
  linarith

end SunIdeal




open Finset ArithmeticFunction

namespace SunIdeal

theorem interval_sum_eq_sub (f : ArithmeticFunction ℤ) (lo hi : ℕ)
    (hlo : 0 < lo) (hle : lo ≤ hi + 1) :
    (∑ d ∈ Icc lo hi, f d) = summatory f hi - summatory f (lo-1) := by
  have he : Icc 1 hi = Icc 1 (lo-1) ∪ Icc lo hi := by
    ext d
    simp only [mem_Icc, mem_union]
    omega
  have hd : Disjoint (Icc 1 (lo-1)) (Icc lo hi) := by
    rw [disjoint_left]
    intro d ha hb
    have ha' := mem_Icc.mp ha
    have hb' := mem_Icc.mp hb
    omega
  unfold summatory
  rw [he, sum_union hd]
  ring

theorem interval_sum_split (f : ℕ → ℤ) (lo hi n : ℕ)
    (hle : lo ≤ hi) (hhi : hi ≤ n) :
    (∑ d ∈ Icc lo n, f d) =
      (∑ d ∈ Icc lo hi, f d) + ∑ d ∈ Icc (hi+1) n, f d := by
  have he : Icc lo n = Icc lo hi ∪ Icc (hi+1) n := by
    ext d
    simp only [mem_Icc, mem_union]
    omega
  have hd : Disjoint (Icc lo hi) (Icc (hi+1) n) := by
    rw [disjoint_left]
    intro d ha hb
    have ha' := mem_Icc.mp ha
    have hb' := mem_Icc.mp hb
    omega
  rw [he, sum_union hd]

theorem quotient_block_end {n lo : ℕ} (hlo : 0 < lo) (hle : lo ≤ n) :
    lo ≤ n/(n/lo) ∧ n/(n/lo) ≤ n :=
  ⟨(Nat.le_div_iff_mul_le (Nat.div_pos hle hlo)).mpr
    (by rw [mul_comm]; exact Nat.div_mul_le_self _ _), Nat.div_le_self _ _⟩

theorem quotient_block_constant {n lo d : ℕ} (hlo : 0 < lo) (hle : lo ≤ n)
    (hd1 : lo ≤ d) (hd2 : d ≤ n/(n/lo)) : n/d = n/lo := by
  have hd : 0 < d := by omega
  apply le_antisymm (Nat.div_le_div_left hd1 hlo)
  apply (Nat.le_div_iff_mul_le hd).mpr
  have h := (Nat.le_div_iff_mul_le (Nat.div_pos hle hlo)).mp hd2
  rwa [mul_comm] at h


def blocks (F g : ℕ → ℤ) (n : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | fuel+1, lo =>
    if lo > n then 0 else
      let q := n/lo
      let hi := n/q
      (F hi - F (lo-1)) * g q + blocks F g n fuel (hi+1)

theorem blocks_correct (f : ArithmeticFunction ℤ) (g : ℕ → ℤ) (n fuel lo : ℕ)
    (hlo : 0 < lo) (hfuel : n+1-lo ≤ fuel) :
    blocks (summatory f) g n fuel lo = ∑ d ∈ Icc lo n, f d * g (n/d) := by
  induction fuel generalizing lo with
  | zero =>
    have he : Icc lo n = ∅ := by
      ext d
      simp only [mem_Icc, notMem_empty, iff_false]
      omega
    simp [blocks, he]
  | succ fuel ih =>
    rw [blocks]
    split
    · rename_i hn
      have he : Icc lo n = ∅ := by
        ext d
        simp only [mem_Icc, notMem_empty, iff_false]
        omega
      simp [he]
    · rename_i hn
      dsimp only
      have he := quotient_block_end hlo (by omega : lo ≤ n)
      rw [ih _ (by omega) (by omega), interval_sum_split _ lo _ _ he.1 he.2]
      congr 1
      rw [← interval_sum_eq_sub f lo _ hlo (by omega), sum_mul]
      apply sum_congr rfl
      intro d hd
      rw [quotient_block_constant hlo (by omega) (mem_Icc.mp hd).1 (mem_Icc.mp hd).2]

theorem summatory_a_blocks (n : ℕ) (hn : 0 < n) :
    summatory aAF n = summatory rAF n.sqrt -
      blocks (summatory rAF) (summatory aAF) n n 2 := by
  rw [summatory_recurrence n hn, blocks_correct _ _ _ _ _ (by omega) (by omega)]

theorem summatory_r_blocks (n : ℕ) :
    summatory rAF n = blocks (summatory chiAF) (fun q => (q : ℤ)) n n 1 := by
  rw [rAF_eq_zeta_mul_chi, mul_comm, summatory_convolution,
    blocks_correct _ _ _ _ _ (by omega) (by omega)]
  apply sum_congr rfl
  intro d hd
  congr 1
  unfold summatory
  have hf : ∀ k ∈ Icc 1 (n/d), (↑(ArithmeticFunction.zeta) : ArithmeticFunction ℤ) k = 1 := by
    intro k hk
    have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
    simp [hk0]
  rw [sum_congr rfl hf]
  simp

end SunIdeal



open Finset ArithmeticFunction

namespace SunIdeal

def chiPrefix (n : ℕ) : ℤ :=
  if n%8 = 0 ∨ n%8 = 7 then 0
  else if n%8 = 3 ∨ n%8 = 4 then 2 else 1

theorem chiPrefix_succ (n : ℕ) : chiPrefix (n+1) = chiPrefix n + chi (n+1) := by
  have hn := Nat.mod_lt n (by decide : 0 < 8)
  have hn2 : (n+1) % 2 = ((n%8)+1)%2 := by omega
  have hn8 : (n+1) % 8 = ((n%8)+1)%8 := by omega
  unfold chiPrefix chi
  rw [hn2, hn8]
  interval_cases n%8 <;> norm_num

theorem chiPrefix_correct (n : ℕ) : chiPrefix n = summatory chiAF n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chiPrefix_succ, ih]
    unfold summatory
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    rfl

def Rcalc (n : ℕ) : ℤ := blocks chiPrefix (fun q => (q : ℤ)) n n 1

theorem Rcalc_correct (n : ℕ) : Rcalc n = summatory rAF n := by
  unfold Rcalc
  rw [show chiPrefix = summatory chiAF from funext chiPrefix_correct]
  exact (summatory_r_blocks n).symm

def Domain (n : ℕ) : Prop := n ≤ 883 ∨ ∃ k : ℕ, 0 < k ∧ n = limit/k

theorem domain_limit {n : ℕ} (h : Domain n) : n ≤ limit := by
  rcases h with h | ⟨k,hk,rfl⟩
  · unfold limit
    omega
  · exact Nat.div_le_self _ _

theorem domain_div {n d : ℕ} (hn : Domain n) (hd : 0 < d) : Domain (n/d) := by
  rcases hn with hn | ⟨k,hk,rfl⟩
  · exact Or.inl ((Nat.div_le_self _ _).trans hn)
  · exact Or.inr ⟨k*d, Nat.mul_pos hk hd, Nat.div_div_eq_div_mul _ _ _⟩

theorem domain_sqrt {n : ℕ} (hn : Domain n) : Domain n.sqrt := by
  left
  have h := domain_limit hn
  unfold limit at h
  have hs := Nat.sqrt_le' n
  nlinarith

def indices : List ℕ :=
  List.range 884 ++ (List.range' 1 883).map (fun k => limit/k)

theorem domain_mem_indices {n : ℕ} (hn : Domain n) : n ∈ indices := by
  unfold indices
  rw [List.mem_append]
  rcases hn with hn | ⟨k,hk,rfl⟩
  · left
    exact List.mem_range.mpr (by omega)
  · by_cases h : limit/k ≤ 883
    · left
      exact List.mem_range.mpr (by omega)
    · right
      apply List.mem_map.mpr
      refine ⟨k, List.mem_range'.mpr ⟨k-1, ?_, by omega⟩, rfl⟩
      have h' : 884 ≤ limit/k := by omega
      have h'' := (Nat.le_div_iff_mul_le hk).mp h'
      unfold limit at h''
      omega

theorem blocks_congr (F G f g : ℕ → ℤ) (n fuel lo : ℕ)
    (hn : Domain n) (hlo : 2 ≤ lo) (hdom : Domain (lo-1))
    (hF : ∀ k, Domain k → F k = f k)
    (hG : ∀ k, Domain k → k < n → G k = g k) :
    blocks F G n fuel lo = blocks f g n fuel lo := by
  induction fuel generalizing lo with
  | zero => rfl
  | succ fuel ih =>
    rw [blocks, blocks]
    split
    · rfl
    · rename_i h
      dsimp only
      have hq : Domain (n/lo) := domain_div hn (by omega)
      have hqpos := Nat.div_pos (show lo ≤ n by omega) (by omega : 0 < lo)
      have hqsmall := Nat.div_lt_self (show 0 < n by omega) (show 1 < lo by omega)
      have hhi := domain_div hn hqpos
      have he := quotient_block_end (show 0 < lo by omega) (show lo ≤ n by omega)
      rw [hF _ hhi, hF _ hdom, hG _ hq hqsmall, ih _ (by omega) (by simpa using hhi)]


theorem aAF_even (n : ℕ) : aAF (2*n) = -aAF n := by
  by_cases hn : n=0
  · simp [hn]
  have hfac : (2*n).factorization = Finsupp.single 2 1 + n.factorization := by
    rw [Nat.factorization_mul (by decide) hn, Nat.prime_two.factorization]
  unfold aAF fromPowers
  have hn2 : 2*n ≠ 0 := Nat.mul_ne_zero (by decide) hn
  simp only [ArithmeticFunction.coe_mk, ite_eq_right hn, ite_eq_right hn2, hfac]
  let s := insert 2 n.primeFactors
  have hs1 : (Finsupp.single 2 1 + n.factorization).support ⊆ s := by
    apply Finsupp.support_add.trans
    rw [Finsupp.support_single _ (by decide : (1 : ℕ) ≠ 0), Nat.support_factorization]
    simp [s]
  have hs2 : n.factorization.support ⊆ s := by
    rw [Nat.support_factorization]
    exact subset_insert _ _
  rw [Finsupp.prod_of_support_subset _ hs1 _ (fun p _ => aPow_zero p),
      Finsupp.prod_of_support_subset _ hs2 _ (fun p _ => aPow_zero p)]
  have hm : 2 ∈ s := mem_insert_self _ _
  rw [← insert_erase hm, prod_insert (notMem_erase _ _), prod_insert (notMem_erase _ _)]
  have hprod : (∏ k ∈ s.erase 2, aPow k (((Finsupp.single 2 1 + n.factorization : ℕ →₀ ℕ)) k)) =
      ∏ k ∈ s.erase 2, aPow k (n.factorization k) := by
    apply prod_congr rfl
    intro k hk
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_erase hk), zero_add]
  rw [hprod, Finsupp.add_apply, Finsupp.single_eq_same]
  simp only [aPow, ite_true]
  rw [add_comm 1, pow_succ]
  ring

end SunIdeal



open Finset

namespace SunIdeal

theorem even_sum (N : ℕ) :
    (∑ n ∈ (Icc 1 N).filter (fun n => n % 2 = 0), aAF n) =
      -summatory aAF (N/2) := by
  unfold summatory
  rw [← sum_neg_distrib]
  symm
  apply sum_nbij (fun n : ℕ => 2*n)
  · intro n hn
    have hh := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi j hj he
    change 2*i = 2*j at he
    omega
  · intro n hn
    obtain ⟨hm, he⟩ := mem_filter.mp hn
    have hh := mem_Icc.mp hm
    exact ⟨n/2, mem_Icc.mpr ⟨by omega, by omega⟩, by change 2*(n/2) = n; omega⟩
  · intro n hn
    exact (aAF_even n).symm

theorem weighted_sum (N : ℕ) :
    (∑ n ∈ Icc 1 N, coeff n) =
      -summatory aAF N - 2*summatory aAF (N/2) := by
  have he (n : ℕ) (hn : n ∈ Icc 1 N) :
      coeff n = (if n%2=0 then 2*aAF n else 0) - aAF n := by
    have hpos := (mem_Icc.mp hn).1
    rw [coeff_eq_aAF n (by omega), ← sign_eq_pow]
    unfold sign
    split_ifs <;> ring
  rw [sum_congr rfl he, sum_sub_distrib, ← sum_filter, ← mul_sum, even_sum]
  unfold summatory
  ring

end SunIdeal


namespace SunIdeal


theorem numeric_blocks_eq (F G : ℕ → ℤ) (n fuel lo : ℕ) :
    SunIdealNumeric.blocks F G n fuel lo = blocks F G n fuel lo := by
  induction fuel generalizing lo with
  | zero => rfl
  | succ fuel ih =>
    rw [SunIdealNumeric.blocks, blocks]
    split
    · rfl
    · simp only [ih]

theorem numeric_prefix_eq (n : ℕ) : SunIdealNumeric.chiPrefix n = chiPrefix n := rfl

theorem numeric_Rcalc_correct (n : ℕ) :
    SunIdealNumeric.Rcalc n = summatory rAF n := by
  unfold SunIdealNumeric.Rcalc
  rw [numeric_blocks_eq, show SunIdealNumeric.chiPrefix = chiPrefix from funext numeric_prefix_eq]
  exact Rcalc_correct n

theorem numeric_r_correct (n : ℕ) (hn : Domain n) :
    SunIdealNumeric.rTable n = summatory rAF n := by
  have hm : n ∈ SunIdealNumeric.indices := domain_mem_indices hn
  have hc := List.all_eq_true.mp SunIdealNumeric.checkR_all n hm
  have h : SunIdealNumeric.rTable n = SunIdealNumeric.Rcalc n := of_decide_eq_true hc
  exact h.trans (numeric_Rcalc_correct n)

theorem numeric_a_correct (n : ℕ) (hn : Domain n) :
    SunIdealNumeric.aTable n = summatory aAF n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hm : n ∈ SunIdealNumeric.indices := domain_mem_indices hn
    have hc := List.all_eq_true.mp SunIdealNumeric.checkA_all n hm
    by_cases hz : n = 0
    · subst n
      have h : SunIdealNumeric.aTable 0 = 0 :=
        of_decide_eq_true (by simpa [SunIdealNumeric.checkA] using hc)
      exact h.trans (by rfl)
    · have h : SunIdealNumeric.sTable n ^ 2 ≤ n ∧
        n < (SunIdealNumeric.sTable n+1)^2 ∧
        SunIdealNumeric.aTable n = SunIdealNumeric.rTable (SunIdealNumeric.sTable n) -
          SunIdealNumeric.blocks SunIdealNumeric.rTable SunIdealNumeric.aTable n n 2 :=
        of_decide_eq_true (by simpa [SunIdealNumeric.checkA, hz] using hc)
      have hs : SunIdealNumeric.sTable n = n.sqrt := Nat.eq_sqrt'.mpr ⟨h.1,h.2.1⟩
      rw [h.2.2, hs, numeric_r_correct _ (domain_sqrt hn), numeric_blocks_eq,
        blocks_congr SunIdealNumeric.rTable SunIdealNumeric.aTable
          (summatory rAF) (summatory aAF) n n 2 hn
          (by decide) (Or.inl (by decide)) numeric_r_correct (fun k hk hlt => ih k hlt hk)]
      exact (summatory_a_blocks n (by omega)).symm

end SunIdeal
