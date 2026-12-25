import Certified3Step004
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 304940824327702437943029728686822071583034617663
private def curveA : Nat := 0
private def curveB : Nat := 132861959223951918718568676593117320875381057826
private def baseX : Nat := 81071165874500279257923444968262113919021268160
private def baseY : Nat := 12142166740686172475548022254406136584880129674
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 70694265010848017395145601542912566022615131398 169420089729127831477579567028471626247964896724

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 610866) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 277960316213306412984363727163605563760871987099 1614344852777185197036653143575185132094201607

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 347903372) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .affine 212332151106481045072679763863437120225539715619 153193923086023731102728425556871218875830438552

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 1482356933) = some checkpoint3 :=
  by decide +kernel

private def checkpoint4 : Point :=
  .affine 196280365963790854783502358886442693788810258303 130270055931357116604509046780824892694845369940

private theorem step4 :
  runChunk candidate curveA curveB basePoint checkpoint3 (32, 1084243603) = some checkpoint4 :=
  by decide +kernel

private def checkpoint5 : Point :=
  .infinity

private theorem step5 :
  runChunk candidate curveA curveB basePoint checkpoint4 (32, 1884391427) = some checkpoint5 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 610866, checkpoint1),
    (32, 347903372, checkpoint2),
    (32, 1482356933, checkpoint3),
    (32, 1084243603, checkpoint4),
    (32, 1884391427, checkpoint5)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, step4, step5, rfl⟩

theorem XausaPrime.p304940824327702437943029728686822071583034617663 : Nat.Prime 304940824327702437943029728686822071583034617663 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 78281720628276123654112524585058438676515285015) (trail := trail)
    XausaPrime.p207866955915270918843237914680527956319766531 (by decide +kernel) (by decide +kernel) validTrail
