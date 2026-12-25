import Certified3Step005
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 23705345413326376251021688775549095388925942236346078504203
private def curveA : Nat := 23705345413326376251021688775549095388925942236346026836328
private def curveB : Nat := 23705345413326376251021688775549095388925942236170304393453
private def baseX : Nat := 22671093357334438583713523048869020356665419982574565836808
private def baseY : Nat := 1499028042182068387001194179358977667444842623464471315849
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 10019202259291480051456342982926890642281124088904845863553 36861909876023071911615295506929454203466091614564899345

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 896140540) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 17932162714056808974457357260402180597384045981356840889231 2613907616431252292574471088784791478518375102294408472289

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 3568106302) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .affine 5470024133143699719922497052219452571029081948048982066826 15303653916863780414827224587491882640853433452721503515495

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 1364153467) = some checkpoint3 :=
  by decide +kernel

private def checkpoint4 : Point :=
  .affine 4857360304036636300518290805524090944147015628016737300760 18106384326537364463902821133631477770611368187984775984991

private theorem step4 :
  runChunk candidate curveA curveB basePoint checkpoint3 (32, 3780476124) = some checkpoint4 :=
  by decide +kernel

private def checkpoint5 : Point :=
  .infinity

private theorem step5 :
  runChunk candidate curveA curveB basePoint checkpoint4 (32, 2293280575) = some checkpoint5 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 896140540, checkpoint1),
    (32, 3568106302, checkpoint2),
    (32, 1364153467, checkpoint3),
    (32, 3780476124, checkpoint4),
    (32, 2293280575, checkpoint5)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, step4, step5, rfl⟩

theorem XausaPrime.p23705345413326376251021688775549095388925942236346078504203 : Nat.Prime 23705345413326376251021688775549095388925942236346078504203 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 5325777746167078944048736789841704842583114331290747889376) (trail := trail)
    XausaPrime.p304940824327702437943029728686822071583034617663 (by decide +kernel) (by decide +kernel) validTrail
