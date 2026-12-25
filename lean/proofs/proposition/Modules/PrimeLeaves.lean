import Mathlib.Tactic.NormNum.Prime
import LucasReplay

theorem XausaPrime.p8821 : Nat.Prime 8821 :=
  XausaLucas.prime_from_evidence 8821 2 [2, 2, 3, 3, 5, 7, 7]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 5 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 7 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 7 from by norm_num) XausaLucas.primes_nil))))))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p5849 : Nat.Prime 5849 :=
  XausaLucas.prime_from_evidence 5849 3 [2, 2, 2, 17, 43]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 17 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 43 from by norm_num) XausaLucas.primes_nil))))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p11699 : Nat.Prime 11699 :=
  XausaLucas.prime_from_evidence 11699 2 [2, 5849]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons XausaPrime.p5849 XausaLucas.primes_nil)) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p107 : Nat.Prime 107 :=
  XausaLucas.prime_from_evidence 107 2 [2, 53]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 53 from by norm_num) XausaLucas.primes_nil)) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p181 : Nat.Prime 181 :=
  XausaLucas.prime_from_evidence 181 2 [2, 2, 3, 3, 5]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 5 from by norm_num) XausaLucas.primes_nil))))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p10861 : Nat.Prime 10861 :=
  XausaLucas.prime_from_evidence 10861 2 [2, 2, 3, 5, 181]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 5 from by norm_num) (XausaLucas.primes_cons XausaPrime.p181 XausaLucas.primes_nil))))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p85997399 : Nat.Prime 85997399 :=
  XausaLucas.prime_from_evidence 85997399 11 [2, 37, 107, 10861]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 37 from by norm_num) (XausaLucas.primes_cons XausaPrime.p107 (XausaLucas.primes_cons XausaPrime.p10861 XausaLucas.primes_nil)))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p798719686102594891 : Nat.Prime 798719686102594891 :=
  XausaLucas.prime_from_evidence 798719686102594891 3 [2, 3, 3, 5, 8821, 11699, 85997399]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 5 from by norm_num) (XausaLucas.primes_cons XausaPrime.p8821 (XausaLucas.primes_cons XausaPrime.p11699 (XausaLucas.primes_cons XausaPrime.p85997399 XausaLucas.primes_nil))))))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p419 : Nat.Prime 419 :=
  XausaLucas.prime_from_evidence 419 2 [2, 11, 19]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 11 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 19 from by norm_num) XausaLucas.primes_nil))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p131 : Nat.Prime 131 :=
  XausaLucas.prime_from_evidence 131 2 [2, 5, 13]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 5 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 13 from by norm_num) XausaLucas.primes_nil))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p461 : Nat.Prime 461 :=
  XausaLucas.prime_from_evidence 461 2 [2, 2, 5, 23]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 5 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 23 from by norm_num) XausaLucas.primes_nil)))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p793843 : Nat.Prime 793843 :=
  XausaLucas.prime_from_evidence 793843 2 [2, 3, 7, 41, 461]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 7 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 41 from by norm_num) (XausaLucas.primes_cons XausaPrime.p461 XausaLucas.primes_nil))))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p623960599 : Nat.Prime 623960599 :=
  XausaLucas.prime_from_evidence 623960599 13 [2, 3, 131, 793843]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons XausaPrime.p131 (XausaLucas.primes_cons XausaPrime.p793843 XausaLucas.primes_nil)))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p17041 : Nat.Prime 17041 :=
  XausaLucas.prime_from_evidence 17041 7 [2, 2, 2, 2, 3, 5, 71]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 5 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 71 from by norm_num) XausaLucas.primes_nil))))))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p853 : Nat.Prime 853 :=
  XausaLucas.prime_from_evidence 853 2 [2, 2, 3, 71]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 71 from by norm_num) XausaLucas.primes_nil)))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p3413 : Nat.Prime 3413 :=
  XausaLucas.prime_from_evidence 3413 2 [2, 2, 853]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons XausaPrime.p853 XausaLucas.primes_nil))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p6827 : Nat.Prime 6827 :=
  XausaLucas.prime_from_evidence 6827 2 [2, 3413]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons XausaPrime.p3413 XausaLucas.primes_nil)) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p6717769 : Nat.Prime 6717769 :=
  XausaLucas.prime_from_evidence 6717769 13 [2, 2, 2, 3, 41, 6827]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 41 from by norm_num) (XausaLucas.primes_cons XausaPrime.p6827 XausaLucas.primes_nil)))))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p14631300883 : Nat.Prime 14631300883 :=
  XausaLucas.prime_from_evidence 14631300883 2 [2, 3, 3, 11, 11, 6717769]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 11 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 11 from by norm_num) (XausaLucas.primes_cons XausaPrime.p6717769 XausaLucas.primes_nil)))))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p29919839801664361 : Nat.Prime 29919839801664361 :=
  XausaLucas.prime_from_evidence 29919839801664361 7 [2, 2, 2, 3, 5, 17041, 14631300883]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 5 from by norm_num) (XausaLucas.primes_cons XausaPrime.p17041 (XausaLucas.primes_cons XausaPrime.p14631300883 XausaLucas.primes_nil))))))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p93866732255762334437383537693 : Nat.Prime 93866732255762334437383537693 :=
  XausaLucas.prime_from_evidence 93866732255762334437383537693 6 [2, 2, 3, 419, 623960599, 29919839801664361]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons XausaPrime.p419 (XausaLucas.primes_cons XausaPrime.p623960599 (XausaLucas.primes_cons XausaPrime.p29919839801664361 XausaLucas.primes_nil)))))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p1151 : Nat.Prime 1151 :=
  XausaLucas.prime_from_evidence 1151 17 [2, 5, 5, 23]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 5 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 5 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 23 from by norm_num) XausaLucas.primes_nil)))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p233 : Nat.Prime 233 :=
  XausaLucas.prime_from_evidence 233 3 [2, 2, 2, 29]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 29 from by norm_num) XausaLucas.primes_nil)))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p31223 : Nat.Prime 31223 :=
  XausaLucas.prime_from_evidence 31223 5 [2, 67, 233]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 67 from by norm_num) (XausaLucas.primes_cons XausaPrime.p233 XausaLucas.primes_nil))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p111406786301 : Nat.Prime 111406786301 :=
  XausaLucas.prime_from_evidence 111406786301 2 [2, 2, 5, 5, 31, 1151, 31223]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 5 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 5 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 31 from by norm_num) (XausaLucas.primes_cons XausaPrime.p1151 (XausaLucas.primes_cons XausaPrime.p31223 XausaLucas.primes_nil))))))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p215237911133533 : Nat.Prime 215237911133533 :=
  XausaLucas.prime_from_evidence 215237911133533 5 [2, 2, 3, 7, 23, 111406786301]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 7 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 23 from by norm_num) (XausaLucas.primes_cons XausaPrime.p111406786301 XausaLucas.primes_nil)))))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p5881 : Nat.Prime 5881 :=
  XausaLucas.prime_from_evidence 5881 31 [2, 2, 2, 3, 5, 7, 7]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 5 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 7 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 7 from by norm_num) XausaLucas.primes_nil))))))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p5351 : Nat.Prime 5351 :=
  XausaLucas.prime_from_evidence 5351 11 [2, 5, 5, 107]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 5 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 5 from by norm_num) (XausaLucas.primes_cons XausaPrime.p107 XausaLucas.primes_nil)))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p13484521 : Nat.Prime 13484521 :=
  XausaLucas.prime_from_evidence 13484521 13 [2, 2, 2, 3, 3, 5, 7, 5351]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 5 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 7 from by norm_num) (XausaLucas.primes_cons XausaPrime.p5351 XausaLucas.primes_nil)))))))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p34734480984439 : Nat.Prime 34734480984439 :=
  XausaLucas.prime_from_evidence 34734480984439 3 [2, 3, 73, 5881, 13484521]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 73 from by norm_num) (XausaLucas.primes_cons XausaPrime.p5881 (XausaLucas.primes_cons XausaPrime.p13484521 XausaLucas.primes_nil))))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p263 : Nat.Prime 263 :=
  XausaLucas.prime_from_evidence 263 5 [2, 131]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons XausaPrime.p131 XausaLucas.primes_nil)) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p691 : Nat.Prime 691 :=
  XausaLucas.prime_from_evidence 691 3 [2, 3, 5, 23]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 5 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 23 from by norm_num) XausaLucas.primes_nil)))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p439 : Nat.Prime 439 :=
  XausaLucas.prime_from_evidence 439 15 [2, 3, 73]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 73 from by norm_num) XausaLucas.primes_nil))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p911 : Nat.Prime 911 :=
  XausaLucas.prime_from_evidence 911 17 [2, 5, 7, 13]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 5 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 7 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 13 from by norm_num) XausaLucas.primes_nil)))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p799859 : Nat.Prime 799859 :=
  XausaLucas.prime_from_evidence 799859 2 [2, 439, 911]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons XausaPrime.p439 (XausaLucas.primes_cons XausaPrime.p911 XausaLucas.primes_nil))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p872164653883 : Nat.Prime 872164653883 :=
  XausaLucas.prime_from_evidence 872164653883 3 [2, 3, 263, 691, 799859]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons XausaPrime.p263 (XausaLucas.primes_cons XausaPrime.p691 (XausaLucas.primes_cons XausaPrime.p799859 XausaLucas.primes_nil))))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p337 : Nat.Prime 337 :=
  XausaLucas.prime_from_evidence 337 10 [2, 2, 2, 2, 3, 7]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 7 from by norm_num) XausaLucas.primes_nil)))))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p239 : Nat.Prime 239 :=
  XausaLucas.prime_from_evidence 239 7 [2, 7, 17]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 7 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 17 from by norm_num) XausaLucas.primes_nil))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p479 : Nat.Prime 479 :=
  XausaLucas.prime_from_evidence 479 13 [2, 239]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons XausaPrime.p239 XausaLucas.primes_nil)) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p29056141 : Nat.Prime 29056141 :=
  XausaLucas.prime_from_evidence 29056141 10 [2, 2, 3, 3, 5, 337, 479]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 5 from by norm_num) (XausaLucas.primes_cons XausaPrime.p337 (XausaLucas.primes_cons XausaPrime.p479 XausaLucas.primes_nil))))))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p191 : Nat.Prime 191 :=
  XausaLucas.prime_from_evidence 191 19 [2, 5, 19]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 5 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 19 from by norm_num) XausaLucas.primes_nil))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p571 : Nat.Prime 571 :=
  XausaLucas.prime_from_evidence 571 3 [2, 3, 5, 19]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 5 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 19 from by norm_num) XausaLucas.primes_nil)))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p39971 : Nat.Prime 39971 :=
  XausaLucas.prime_from_evidence 39971 2 [2, 5, 7, 571]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 5 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 7 from by norm_num) (XausaLucas.primes_cons XausaPrime.p571 XausaLucas.primes_nil)))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p167958143 : Nat.Prime 167958143 :=
  XausaLucas.prime_from_evidence 167958143 5 [2, 11, 191, 39971]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 11 from by norm_num) (XausaLucas.primes_cons XausaPrime.p191 (XausaLucas.primes_cons XausaPrime.p39971 XausaLucas.primes_nil)))) (by decide +kernel) (by decide +kernel)

theorem XausaPrime.p907720080229746319 : Nat.Prime 907720080229746319 :=
  XausaLucas.prime_from_evidence 907720080229746319 6 [2, 3, 31, 29056141, 167958143]
    (by decide) (by decide) (by decide) (XausaLucas.primes_cons (show Nat.Prime 2 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 3 from by norm_num) (XausaLucas.primes_cons (show Nat.Prime 31 from by norm_num) (XausaLucas.primes_cons XausaPrime.p29056141 (XausaLucas.primes_cons XausaPrime.p167958143 XausaLucas.primes_nil))))) (by decide +kernel) (by decide +kernel)

