import Certified3Step006
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 142232072479958257506130132653914532839739390358468986685787
private def curveA : Nat := 142232072479958257506130132653914532839739390358468836157787
private def curveB : Nat := 142232072479958257506130132653914532839739390357839578941787
private def baseX : Nat := 115245143885476881793830856890954297567394201291157410796059
private def baseY : Nat := 142011484623749013851121489819490228566488505529024335588568
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 99988112666688236638882068791126045001840179049617557603928 138771509412845646946971880142762826035829589094004942969204

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 3) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 125997828919568592557374969679846651270924522867179637790713 63470389476712351449779006376453766767640939129136522260568

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 3334953641) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .affine 104151139300643261128613452980463302775456915293997206205308 95615388409458275796908234096528362363639493947111640421359

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 1240668902) = some checkpoint3 :=
  by decide +kernel

private def checkpoint4 : Point :=
  .affine 17602851492238239827149466194005735132762437177617364398023 13240806301640936553678477988984888764868510194503421555738

private theorem step4 :
  runChunk candidate curveA curveB basePoint checkpoint3 (32, 1207332672) = some checkpoint4 :=
  by decide +kernel

private def checkpoint5 : Point :=
  .affine 84803864589405048128689116078146597355449685401307274345988 111627865245238335684582775125565410914520757886789472753971

private theorem step5 :
  runChunk candidate curveA curveB basePoint checkpoint4 (32, 1180862698) = some checkpoint5 :=
  by decide +kernel

private def checkpoint6 : Point :=
  .affine 107115498671317832074827945468026275898600203031272682155815 91364166348908057218593001932961332594720672675530234937052

private theorem step6 :
  runChunk candidate curveA curveB basePoint checkpoint5 (32, 3836246948) = some checkpoint6 :=
  by decide +kernel

private def checkpoint7 : Point :=
  .infinity

private theorem step7 :
  runChunk candidate curveA curveB basePoint checkpoint6 (32, 877438219) = some checkpoint7 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 3, checkpoint1),
    (32, 3334953641, checkpoint2),
    (32, 1240668902, checkpoint3),
    (32, 1207332672, checkpoint4),
    (32, 1180862698, checkpoint5),
    (32, 3836246948, checkpoint6),
    (32, 877438219, checkpoint7)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, step4, step5, step6, step7, rfl⟩

theorem XausaPrime.p142232072479958257506130132653914532839739390358468986685787 : Nat.Prime 142232072479958257506130132653914532839739390358468986685787 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 21178538857253294002369997106485895622073114684253787973917) (trail := trail)
    XausaPrime.p23705345413326376251021688775549095388925942236346078504203 (by decide +kernel) (by decide +kernel) validTrail
