import Certified6Step005
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 159126524959695653747648977280015297015563060024919993490213686722864609
private def curveA : Nat := 0
private def curveB : Nat := 65017930035334436389987068295133674952556672651542756671503663414039048
private def baseX : Nat := 140971288575305040454634069580826059487959942002153089865671337932544375
private def baseY : Nat := 109362261723704959299961145786009732507614093072498000014543879246962058
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 39638513857295926473267438839714567991932659213808554510167412231780659 147627893321766932596243369502570338259131629060060864784408470645370814

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 294322810) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 43711085943235315118462639121163332091355888977066199841822496793464466 105918911183079892264802285587916841607956579025772150000285139604586859

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 1390287748) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .affine 16165220297589469913166881440305491963088079722764719013581183755937946 52353343471430371693163618012232619815021385097343972471879359379051081

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 658140658) = some checkpoint3 :=
  by decide +kernel

private def checkpoint4 : Point :=
  .affine 112254013519708465733477772782532366082646324251495888727884943589343287 2249987699733451515863810339805419024491353741890131867088626877451740

private theorem step4 :
  runChunk candidate curveA curveB basePoint checkpoint3 (32, 40920660) = some checkpoint4 :=
  by decide +kernel

private def checkpoint5 : Point :=
  .affine 112547843127638602890156684350337832028702906500413630137799741592943809 2598521438444631521269685882568457298108514757228223242489785813977209

private theorem step5 :
  runChunk candidate curveA curveB basePoint checkpoint4 (32, 2218530616) = some checkpoint5 :=
  by decide +kernel

private def checkpoint6 : Point :=
  .affine 120791447706983782428418339430661081314606148800447915687732929110408932 67225503866863958081127988674062919537946699582858733163267565170843251

private theorem step6 :
  runChunk candidate curveA curveB basePoint checkpoint5 (32, 774480173) = some checkpoint6 :=
  by decide +kernel

private def checkpoint7 : Point :=
  .infinity

private theorem step7 :
  runChunk candidate curveA curveB basePoint checkpoint6 (32, 3745639333) = some checkpoint7 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 294322810, checkpoint1),
    (32, 1390287748, checkpoint2),
    (32, 658140658, checkpoint3),
    (32, 40920660, checkpoint4),
    (32, 2218530616, checkpoint5),
    (32, 774480173, checkpoint6),
    (32, 3745639333, checkpoint7)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, step4, step5, step6, step7, rfl⟩

theorem XausaPrime.p159126524959695653747648977280015297015563060024919993490213686722864609 : Nat.Prime 159126524959695653747648977280015297015563060024919993490213686722864609 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 134113647716804279120478363038324352550436820532405485961236555402000668) (trail := trail)
    XausaPrime.p1847494223446792139272143331437174727571642290002333590734348872613 (by decide +kernel) (by decide +kernel) validTrail
