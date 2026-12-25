import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Logic.Function.Iterate

def karttunenStep (x : ℕ) : Prop :=
  3 ∣ x ^ 2 + x + 1 ∧ Nat.Prime ((x ^ 2 + x + 1) / 3)

def karttunenValue (n j : ℕ) : ℕ :=
  (fun x : ℕ => (x ^ 2 + x + 1) / 3)^[j] n

def karttunenRun (n k : ℕ) : Prop :=
  (∀ j : ℕ, j < k → karttunenStep (karttunenValue n j)) ∧
  ¬ karttunenStep (karttunenValue n k)

def wishpool_target_prop : Prop :=
  karttunenRun 1547953183 6
