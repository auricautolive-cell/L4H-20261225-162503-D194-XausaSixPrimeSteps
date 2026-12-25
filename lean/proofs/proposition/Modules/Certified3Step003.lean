import Certified3Step002
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 103006420176051000417869346027779090208401
private def curveA : Nat := 68589892262068334206035050357470891596645
private def curveB : Nat := 0
private def baseX : Nat := 27409614122952387962815476210251816578477
private def baseY : Nat := 36355788930781114503926302329105419815815
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 9686382578077438794013675250395653529757 39395587858923036936842741673782768843716

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 2628) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 13991265903604725360099846056641048291283 87698916358463846394671247155990784471714

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 3395689704) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .affine 28471219724993595122437188917448987559561 46112155053390956039243416104985137285962

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 1042047271) = some checkpoint3 :=
  by decide +kernel

private def checkpoint4 : Point :=
  .infinity

private theorem step4 :
  runChunk candidate curveA curveB basePoint checkpoint3 (32, 3382995669) = some checkpoint4 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 2628, checkpoint1),
    (32, 3395689704, checkpoint2),
    (32, 1042047271, checkpoint3),
    (32, 3382995669, checkpoint4)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, step4, rfl⟩

theorem XausaPrime.p103006420176051000417869346027779090208401 : Nat.Prime 103006420176051000417869346027779090208401 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 8604131978495666552958573917577049652939) (trail := trail)
    XausaPrime.p208274250506414573296295623289557 (by decide +kernel) (by decide +kernel) validTrail
