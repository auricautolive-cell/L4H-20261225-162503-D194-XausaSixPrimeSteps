import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Defs
import XausaEcpp

namespace Hex.ECPP

private def inverseAt (n d : ℕ) : ℕ := (d.gcdA n % (n : ℤ)).toNat

private def witnessesAt (n : ℕ) : Point → Point → List ℕ
  | .affine x y, .affine u v =>
      if x = u then
        if (y + v) % n = 0 then [] else [inverseAt n (2 * y % n)]
      else [inverseAt n (modSub n u x)]
  | _, _ => []

private def plan (n a digit : ℕ) (Q : Point) :
    ℕ → Point → List ℕ → Option (List ℕ)
  | 0, _, acc => some acc.reverse
  | k+1, R, acc => do
      let w := witnessesAt n R R
      let (D, rest) ← add? n a R R w
      if !rest.isEmpty then none
      else if digit.testBit k then
        let v := witnessesAt n D Q
        let (T, tail) ← add? n a D Q v
        if !tail.isEmpty then none
        else plan n a digit Q k T (v ++ w ++ acc)
      else plan n a digit Q k D (w ++ acc)

def runChunk (n a b : ℕ) (Q R : Point) (chunk : ℕ × ℕ) : Option Point := do
  let ws ← plan n a chunk.2 Q chunk.1 R []
  let (T, rest) ← replayBits n a b chunk.2 Q chunk.1 R ws
  if rest.isEmpty then some T else none

private def runChunks (n a b : ℕ) (Q : Point) :
    List (ℕ × ℕ) → Point → ℕ → Option (Point × ℕ)
  | [], R, accumulated => some (R, accumulated)
  | (width, digit) :: chunks, R, accumulated => do
      let next ← runChunk n a b Q R (width, digit)
      runChunks n a b Q chunks next
        (accumulated * 2^width + digit % 2^width)

private theorem runChunk_rep {p n a b width digit : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) {Q R T : Point}
    {V U : (shortCurve p a b).toAffine.Point}
    (hQ : Q.Rep p a b V) (hR : R.Rep p a b U)
    (h : runChunk n a b Q R (width, digit) = some T) :
    T.Rep p a b ((2^width) • U + (digit % 2^width) • V) := by
  unfold runChunk at h
  cases hplan : plan n a digit Q width R [] with
  | none => simp [hplan] at h
  | some ws =>
    cases hreplay : replayBits n a b digit Q width R ws with
    | none => simp [hplan, hreplay] at h
    | some pair =>
      obtain ⟨S, tail⟩ := pair
      simp [hplan, hreplay] at h
      rcases h with ⟨rfl, rfl⟩
      exact replayBits_rep hp hn Q V hQ width U hR hreplay

private theorem runChunks_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {Q : Point} {V : (shortCurve p a b).toAffine.Point} (hQ : Q.Rep p a b V)
    (chunks : List (ℕ × ℕ)) {R T : Point} {k result : ℕ}
    (hR : R.Rep p a b (k • V))
    (h : runChunks n a b Q chunks R k = some (T, result)) :
    T.Rep p a b (result • V) := by
  induction chunks generalizing R T k result with
  | nil =>
    have he : R = T ∧ k = result := by simpa [runChunks] using h
    rcases he with ⟨rfl, rfl⟩
    exact hR
  | cons chunk chunks ih =>
    obtain ⟨width, digit⟩ := chunk
    cases hs : runChunk n a b Q R (width, digit) with
    | none => simp [runChunks, hs] at h
    | some next =>
      have hnext := runChunk_rep hp hn hQ hR hs
      rw [← mul_nsmul, ← add_nsmul] at hnext
      apply ih hnext
      simpa [runChunks, hs] using h

def checkChunkHeader (n a b x y u q : ℕ) : Bool :=
  (3 < n) && (n % 6 == 1 || n % 6 == 5) &&
  ((q - 1)^2 > 4*n) &&
  onCurve n a b x y && (((4*a*a*a + 27*b*b)*u)%n == 1)

def verifyChunks (n a b x y u q : ℕ) (chunks : List (ℕ × ℕ)) : Bool :=
  checkChunkHeader n a b x y u q &&
  match runChunks n a b (.affine x y) chunks .infinity 0 with
  | some (.infinity, scalar) => scalar == q
  | _ => false

theorem prime_of_verified_chunks {n a b x y u q : ℕ} {chunks : List (ℕ × ℕ)}
    (hq : q.Prime) (h : verifyChunks n a b x y u q chunks = true) : n.Prime := by
  simp only [verifyChunks, checkChunkHeader, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_iff] at h
  obtain ⟨⟨⟨⟨⟨hn, hmod⟩, hsize⟩, hc⟩, hi⟩, hr⟩ := h
  cases hruns : runChunks n a b (.affine x y) chunks .infinity 0 with
  | none => simp [hruns] at hr
  | some pair =>
    obtain ⟨R, result⟩ := pair
    cases R with
    | affine => simp [hruns] at hr
    | infinity =>
      simp only [hruns, beq_iff_eq] at hr
      subst result
      by_contra hnprime
      let p := n.minFac
      have pp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
      have pd : p ∣ n := Nat.minFac_dvd n
      have ps : p^2 ≤ n := Nat.minFac_sq_le_self (by omega : 0 < n) hnprime
      let _ : Fact p.Prime := ⟨pp⟩
      have p3 := prime_divisor_gt_three pp pd hmod
      let _ : (shortCurve p a b).toAffine.IsElliptic := shortCurve_elliptic pp p3 pd hi
      obtain ⟨P, hP, hP0⟩ := startingPoint_rep pp p3 pd hi hc
      have hinfty : Point.infinity.Rep p a b ((0:ℕ) • P) := by simp [Point.Rep]
      have hzero : q • P = 0 := runChunks_rep pd (by omega) hP chunks hinfty hruns
      exact minFac_contradiction hq ps hP0 hzero hsize


abbrev TrailChunk := ℕ × ℕ × Point

def TrailChunk.nextScalar (k : ℕ) (chunk : TrailChunk) : ℕ :=
  k * 2^chunk.1 + chunk.2.1 % 2^chunk.1

def TrailValid (n a b : ℕ) (Q : Point) : Point → List TrailChunk → Prop
  | R, [] => R = .infinity
  | R, (width, digit, T) :: trail =>
      runChunk n a b Q R (width, digit) = some T ∧ TrailValid n a b Q T trail

private theorem runChunks_of_validTrail {n a b : ℕ} {Q : Point}
    (trail : List TrailChunk) {R : Point} (k : ℕ)
    (h : TrailValid n a b Q R trail) :
    runChunks n a b Q (trail.map fun chunk => (chunk.1, chunk.2.1)) R k =
      some (.infinity, trail.foldl TrailChunk.nextScalar k) := by
  induction trail generalizing R k with
  | nil =>
    have hR : R = .infinity := h
    simp [hR, runChunks]
  | cons chunk trail ih =>
    obtain ⟨width, digit, T⟩ := chunk
    obtain ⟨hstep, hrest⟩ := h
    simpa [runChunks, hstep, TrailChunk.nextScalar] using
      ih (k * 2^width + digit % 2^width) hrest

theorem prime_of_verified_trail {n a b x y u q : ℕ} {trail : List TrailChunk}
    (hq : q.Prime) (hheader : checkChunkHeader n a b x y u q = true)
    (hscalar : trail.foldl TrailChunk.nextScalar 0 = q)
    (htrace : TrailValid n a b (.affine x y) .infinity trail) : n.Prime := by
  apply prime_of_verified_chunks (a := a) (b := b) (x := x) (y := y) (u := u) (chunks := trail.map fun chunk => (chunk.1, chunk.2.1)) hq
  simp [verifyChunks, hheader, runChunks_of_validTrail trail 0 htrace, hscalar]

end Hex.ECPP
