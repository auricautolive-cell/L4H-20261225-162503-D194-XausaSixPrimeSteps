import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum

namespace XausaLucas

def modPower (a n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | fuel + 1, e =>
      if e = 0 then 1 % n
      else
        let half := modPower a n fuel (e / 2)
        if e % 2 = 0 then (half * half) % n else (half * half * a) % n

theorem modPower_cast (a n : ℕ) (fuel e : ℕ) (h : e < 2^fuel) :
    (modPower a n fuel e : ZMod n) = (a : ZMod n)^e := by
  induction fuel generalizing e with
  | zero =>
    have hz : e = 0 := by omega
    subst e
    simp [modPower, ZMod.natCast_mod]
  | succ fuel ih =>
    by_cases hz : e = 0
    · subst e
      simp [modPower, ZMod.natCast_mod]
    have hhalf : e / 2 < 2^fuel :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by simpa only [pow_succ] using h)
    have hcast := ih (e / 2) hhalf
    by_cases hparity : e % 2 = 0
    · have heven : (e / 2) * 2 = e := by omega
      simp only [modPower, hz, ite_false, hparity, ite_true, ZMod.natCast_mod,
        Nat.cast_mul, hcast]
      rw [← pow_two, ← pow_mul, heven]
    · have hodd : (e / 2) * 2 + 1 = e := by omega
      simp only [modPower, hz, hparity, ite_false, ZMod.natCast_mod, Nat.cast_mul, hcast]
      rw [← pow_two, ← pow_mul, ← pow_succ, hodd]

theorem primes_nil : ∀ q ∈ ([] : List ℕ), q.Prime := by simp

theorem primes_cons {p : ℕ} {xs : List ℕ} (hp : p.Prime)
    (hxs : ∀ q ∈ xs, q.Prime) : ∀ q ∈ p :: xs, q.Prime := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hm
  · exact hp
  · exact hxs q hm

theorem prime_dvd_prod_mem {q : ℕ} (hq : q.Prime) {xs : List ℕ}
    (hxs : ∀ t ∈ xs, t.Prime) (hd : q ∣ xs.prod) : q ∈ xs := by
  induction xs with
  | nil =>
    simp only [List.prod_nil] at hd
    exact (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | cons x xs ih =>
    simp only [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hx | ht
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hxs x (List.mem_cons_self ..))).mp hx))
    · exact List.mem_cons.mpr (Or.inr (ih (fun t ht' => hxs t
        (List.mem_cons_of_mem _ ht')) ht))

theorem prime_from_evidence (n a : ℕ) (xs : List ℕ) (hn : 2 ≤ n)
    (hsize : n - 1 < 2^128)
    (hprod : xs.prod = n - 1)
    (hprimes : ∀ p ∈ xs, p.Prime)
    (hfull : modPower a n 128 (n - 1) = 1)
    (hparts : xs.all (fun p => modPower a n 128 ((n - 1) / p) % n != 1) = true) :
    n.Prime := by
  apply lucas_primality n (a : ZMod n)
  · simpa only [hfull, Nat.cast_one] using (modPower_cast a n 128 (n - 1) hsize).symm
  · intro p hp hd
    have hm := prime_dvd_prod_mem hp hprimes (hprod ▸ hd)
    have hpart := (List.all_eq_true.mp hparts) p hm
    have hbound : (n - 1) / p < 2^128 := (Nat.div_le_self _ _).trans_lt hsize
    intro he
    rw [← modPower_cast a n 128 ((n - 1)/p) hbound] at he
    have he' : (modPower a n 128 ((n - 1) / p) : ZMod n) = ((1 : ℕ) : ZMod n) := by
      simpa only [Nat.cast_one] using he
    have hv := (ZMod.natCast_eq_natCast_iff' _ _ n).mp he'
    rw [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
    simp [hv] at hpart

end XausaLucas

