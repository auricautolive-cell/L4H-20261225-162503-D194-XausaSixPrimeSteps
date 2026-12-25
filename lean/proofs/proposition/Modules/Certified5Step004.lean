import Certified5Step003
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 116031230282653954202040499826900168609059872457
private def curveA : Nat := 0
private def curveB : Nat := 70889910042479628992935944657674054274218750550
private def baseX : Nat := 106002743216438119212828388853196252573480303378
private def baseY : Nat := 89813486464583994804197451215023749455729039897
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 21202919595759731060122826985396631364882715274 108734057248151082781176642846396979594067997795

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 63842) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 40011137428076094049179771276859541605166938687 98497598619134371818726003854912800281324398656

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 4034656211) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .affine 100584565291714394172793394544374586777417112039 87826651375960131248276555953530908202657557130

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 120494717) = some checkpoint3 :=
  by decide +kernel

private def checkpoint4 : Point :=
  .affine 76640914633272743080384051979689508408580434469 100833051201591893123344606433931927556353454273

private theorem step4 :
  runChunk candidate curveA curveB basePoint checkpoint3 (32, 1043354300) = some checkpoint4 :=
  by decide +kernel

private def checkpoint5 : Point :=
  .infinity

private theorem step5 :
  runChunk candidate curveA curveB basePoint checkpoint4 (32, 2411776859) = some checkpoint5 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 63842, checkpoint1),
    (32, 4034656211, checkpoint2),
    (32, 120494717, checkpoint3),
    (32, 1043354300, checkpoint4),
    (32, 2411776859, checkpoint5)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, step4, step5, rfl⟩

theorem XausaPrime.p116031230282653954202040499826900168609059872457 : Nat.Prime 116031230282653954202040499826900168609059872457 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 23657399404244792355372118148264744555499009083) (trail := trail)
    XausaPrime.p21724626527364529901149740494783831993273179 (by decide +kernel) (by decide +kernel) validTrail
