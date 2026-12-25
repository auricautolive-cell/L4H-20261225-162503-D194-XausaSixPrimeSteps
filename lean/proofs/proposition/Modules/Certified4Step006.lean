import Certified4Step005
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 2296935363473494795321440556581261832438373355711541781341
private def curveA : Nat := 0
private def curveB : Nat := 1771946649875121407467328122773350798514518552549752421902
private def baseX : Nat := 12508555731953116938398599023477554577102819900556862928
private def baseY : Nat := 2118337674268767172621266029518068573001159078954448641505
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 862470802030911813677447776627684057430112442149217354426 1849407216192441732497029026820287401460308687945891728196

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 9790322) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 1802181593897852879216814835795533938965258819292909154927 2025875859653052795696480545693358915337523440395789410982

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 352865405) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .affine 260176597608921634219080525201768067356381862386550761455 97167169645025583378840537187270516041410739038503036208

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 3177260096) = some checkpoint3 :=
  by decide +kernel

private def checkpoint4 : Point :=
  .affine 1024728489113426462000471876008861613496549663072319235666 615799053454138353682456380458847570758736741406322356861

private theorem step4 :
  runChunk candidate curveA curveB basePoint checkpoint3 (32, 3088486372) = some checkpoint4 :=
  by decide +kernel

private def checkpoint5 : Point :=
  .infinity

private theorem step5 :
  runChunk candidate curveA curveB basePoint checkpoint4 (32, 2349077193) = some checkpoint5 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 9790322, checkpoint1),
    (32, 352865405, checkpoint2),
    (32, 3177260096, checkpoint3),
    (32, 3088486372, checkpoint4),
    (32, 2349077193, checkpoint5)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, step4, step5, rfl⟩

theorem XausaPrime.p2296935363473494795321440556581261832438373355711541781341 : Nat.Prime 2296935363473494795321440556581261832438373355711541781341 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 1376606537247327135594780789101096325830988188447301040443) (trail := trail)
    XausaPrime.p3331473971035013811103480235170004247930737353 (by decide +kernel) (by decide +kernel) validTrail
