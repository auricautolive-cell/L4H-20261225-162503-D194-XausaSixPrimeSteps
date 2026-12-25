import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Target

namespace XausaSix

open Function

private def g (t : ℕ) : ℕ := t * (t + 1)

private lemma value_eq (j t : ℕ) :
    karttunenValue (3*t+1) j = 3*g^[j] t+1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [karttunenValue, iterate_succ_apply']
    change ((karttunenValue (3*t+1) j)^2 + karttunenValue (3*t+1) j + 1) / 3 = _
    rw [ih, iterate_succ_apply']
    have h (u : ℕ) : (3*u+1)^2 + (3*u+1) + 1 = 3*(3*g u+1) := by
      unfold g
      ring
    rw [h]
    omega

private lemma g_modEq {p a b : ℕ} (h : a ≡ b [MOD p]) (j : ℕ) :
    g^[j] a ≡ g^[j] b [MOD p] := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    exact ih.mul (ih.add (Nat.ModEq.refl 1))

private lemma le_g_iterate (j t : ℕ) : t ≤ g^[j] t := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply']
    exact ih.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem seventh_value_composite : ¬ Nat.Prime (karttunenValue 1547953183 7) := by
  have hstart : 1547953183 = 3 * 515984394 + 1 := by decide
  rw [hstart, value_eq]
  have hmod : 515984394 ≡ 27 [MOD 31] := by decide
  have hdiv : 31 ∣ 3*g^[7] 515984394+1 := by
    have h_cong := ((g_modEq hmod 7).mul_left 3).add (Nat.ModEq.refl 1)
    exact Nat.modEq_zero_iff_dvd.mp (h_cong.trans (by decide))
  have ht : 31 < 3*g^[7] 515984394+1 := by
    have hbig := le_g_iterate 7 515984394
    omega
  intro hp
  rcases (Nat.dvd_prime hp).mp hdiv with hs | hs
  · exact (by decide : (31 : ℕ) ≠ 1) hs
  · exact (ne_of_lt ht) hs

theorem terminal_test_fails : ¬ karttunenStep (karttunenValue 1547953183 6) := by
  intro h
  apply seventh_value_composite
  simpa only [karttunenValue, iterate_succ_apply'] using h.2

end XausaSix

