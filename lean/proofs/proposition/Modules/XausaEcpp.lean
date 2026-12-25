import XausaScalar
import Mathlib.GroupTheory.OrderOfElement

namespace Hex.ECPP

/-- For any fixed abscissa there are at most two possible ordinates. -/
private theorem ordinates (p a b : ℕ) [Fact p.Prime] {x y z : ZMod p}
    (hy : (shortCurve p a b).toAffine.Equation x y)
    (hz : (shortCurve p a b).toAffine.Equation x z) : y = z ∨ y = -z := by
  have hy' := (WeierstrassCurve.Affine.equation_iff _ _).mp hy
  have hz' := (WeierstrassCurve.Affine.equation_iff _ _).mp hz
  simp [shortCurve] at hy' hz'
  have hf : (y - z) * (y + z) = 0 := by
    calc
      _ = y ^ 2 - z ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr (hy'.trans hz'.symm)
  rcases mul_eq_zero.mp hf with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

private theorem point_count_bound (p a b : ℕ) [Fact p.Prime] :
    ∃ _ : Finite (shortCurve p a b).toAffine.Point,
      Nat.card (shortCurve p a b).toAffine.Point ≤ 2*p+1 := by
  classical
  let W := (shortCurve p a b).toAffine
  let pick (x : ZMod p) : ZMod p :=
    if h : ∃ y, W.Equation x y then Classical.choose h else 0
  have spec (x : ZMod p) (h : ∃ y, W.Equation x y) : W.Equation x (pick x) := by
    simpa only [pick, dite_eq_left h] using Classical.choose_spec h
  let f : W.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y = pick x))
  have hinj : Function.Injective f := by
    rintro (_ | ⟨x, y, hy⟩) (_ | ⟨x', y', hy'⟩) hEq
    · rfl
    · simp [f] at hEq
    · simp [f] at hEq
    · simp only [f, Option.some.injEq, Prod.mk.injEq] at hEq
      obtain ⟨rfl, hbit⟩ := hEq
      have ey := (WeierstrassCurve.Affine.nonsingular_iff _ _).mp hy |>.1
      have ey' := (WeierstrassCurve.Affine.nonsingular_iff _ _).mp hy' |>.1
      have er := spec x ⟨y, ey⟩
      have hyz : y = y' := by
        by_cases h : y = pick x
        · have h' : y' = pick x := by simpa [h] using hbit.symm
          exact h.trans h'.symm
        · have h' : y' ≠ pick x := by simpa [h] using hbit.symm
          exact ((ordinates p a b ey er).resolve_left h).trans
            ((ordinates p a b ey' er).resolve_left h').symm
      subst y'
      rfl
  refine ⟨Finite.of_injective f hinj, ?_⟩
  calc
    Nat.card W.Point ≤ Nat.card (Option (ZMod p × Bool)) :=
      Nat.card_le_card_of_injective f hinj
    _ = 2*p+1 := by simp [Nat.card_eq_fintype_card, ZMod.card, mul_comm]

theorem minFac_contradiction {p n a b q : ℕ} [Fact p.Prime]
    {P : (shortCurve p a b).toAffine.Point}
    (hq : q.Prime) (ps : p^2 ≤ n) (hP0 : P ≠ 0) (hzero : q • P = 0)
    (hsize : 4*n < (q - 1)^2) : False := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨finitePoints, hcard⟩ := point_count_bound p a b
  let _ : Finite (shortCurve p a b).toAffine.Point := finitePoints
  have horder : addOrderOf P = q := addOrderOf_eq_prime hzero hP0
  have hd : q ∣ Nat.card (shortCurve p a b).toAffine.Point :=
    horder ▸ addOrderOf_dvd_natCard P
  have hh : q ≤ 2*p+1 := (Nat.le_of_dvd Nat.card_pos hd).trans hcard
  have hle : (q - 1)^2 ≤ 4*n := calc
    _ ≤ (2*p)^2 := Nat.pow_le_pow_left (by omega) 2
    _ = 4*p^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 ps
  exact (not_lt_of_ge hle) hsize

end Hex.ECPP
