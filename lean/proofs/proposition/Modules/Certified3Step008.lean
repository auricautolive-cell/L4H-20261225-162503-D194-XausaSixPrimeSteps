import Certified3Step007
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 15073489072855257362796548780546744266806827061491949816765436888648291
private def curveA : Nat := 15073489072855257362796548780546744266806827061491949816765436738120291
private def curveB : Nat := 15073489072855257362796548780546744266806827061491949816764807480904291
private def baseX : Nat := 5893438847248763094898475950579662922187171108558147494038528618734123
private def baseY : Nat := 9925411209647357665694167492453777678764669196346462512273313977030747
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 14555427488741213333805568092456479729230701562957326899648291646180107 3836224648778230013437160174451626602556437395839193653974158565815991

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 22) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 2739959718882457051245437846844015996793220331389923487089835294311462 2699654609671497963446089006380298416613196777340797262913966561890551

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 2829852663) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .affine 4011720795206616441880833020460144406812151938878120402457274090949001 2173182157154611089175013992369221640476337647474235446643407918657814

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 3149046117) = some checkpoint3 :=
  by decide +kernel

private def checkpoint4 : Point :=
  .affine 4574733279818626258832051132812030223508401153455973274608442499061590 630472833985410483568370318400873789437450997525894746401436794851229

private theorem step4 :
  runChunk candidate curveA curveB basePoint checkpoint3 (32, 2949028745) = some checkpoint4 :=
  by decide +kernel

private def checkpoint5 : Point :=
  .affine 9790329044105910670794120962003625971815983056311977335436932609740622 11997876549189537023434337916194735432432012418816949165019677538065216

private theorem step5 :
  runChunk candidate curveA curveB basePoint checkpoint4 (32, 2038596912) = some checkpoint5 :=
  by decide +kernel

private def checkpoint6 : Point :=
  .affine 14045950420914339230335751140497255956433530001503103044442249801115417 6197316558928452102521814435843779808690367067300912835965324355017738

private theorem step6 :
  runChunk candidate curveA curveB basePoint checkpoint5 (32, 1461168930) = some checkpoint6 :=
  by decide +kernel

private def checkpoint7 : Point :=
  .infinity

private theorem step7 :
  runChunk candidate curveA curveB basePoint checkpoint6 (32, 2400209243) = some checkpoint7 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 22, checkpoint1),
    (32, 2829852663, checkpoint2),
    (32, 3149046117, checkpoint3),
    (32, 2949028745, checkpoint4),
    (32, 2038596912, checkpoint5),
    (32, 1461168930, checkpoint6),
    (32, 2400209243, checkpoint7)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, step4, step5, step6, step7, rfl⟩

theorem XausaPrime.p15073489072855257362796548780546744266806827061491949816765436888648291 : Nat.Prime 15073489072855257362796548780546744266806827061491949816765436888648291 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 11999920891267392952541673771008029015979717338745617974952446681210578) (trail := trail)
    XausaPrime.p142232072479958257506130132653914532839739390358468986685787 (by decide +kernel) (by decide +kernel) validTrail
