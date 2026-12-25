import Certified6Step003
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 1442228121348003231281922975360790820933946249627776224010841127
private def curveA : Nat := 90890928926236828396161406732699527688307935752991548049497493
private def curveB : Nat := 303614196777081406415364416880793024058929108338705657989287825
private def baseX : Nat := 1355396899658140465424309116644239845325629039989666465978427534
private def baseY : Nat := 1034338043330252234137383945710510472531736375715085958933151720
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 1248162257885953597125606566985928326543980137605416563204627758 1248127289777715133977944454316070940858316072098559228899811345

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 14732) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 231993160104455535686126909003114259966410035440816365636556268 143361320637277450024565441355022914489905809790672070796507070

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 1500614562) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .affine 1431802133207921179940884820835551859723314781088582827366303235 1261186699732085167272060176116926772367918273123337649885777910

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 59304445) = some checkpoint3 :=
  by decide +kernel

private def checkpoint4 : Point :=
  .affine 1354160831217140188885977210577980034087995291236590584266639819 1209014017515904658643557518738772215887372445795884440069989966

private theorem step4 :
  runChunk candidate curveA curveB basePoint checkpoint3 (32, 2672191188) = some checkpoint4 :=
  by decide +kernel

private def checkpoint5 : Point :=
  .affine 1028957947966492632143538911387487768959784637559754353581337430 1322678922373541528979314656547178184342546784017072337672349059

private theorem step5 :
  runChunk candidate curveA curveB basePoint checkpoint4 (32, 569850840) = some checkpoint5 :=
  by decide +kernel

private def checkpoint6 : Point :=
  .infinity

private theorem step6 :
  runChunk candidate curveA curveB basePoint checkpoint5 (32, 2725299151) = some checkpoint6 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 14732, checkpoint1),
    (32, 1500614562, checkpoint2),
    (32, 59304445, checkpoint3),
    (32, 2672191188, checkpoint4),
    (32, 569850840, checkpoint5),
    (32, 2725299151, checkpoint6)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, step4, step5, step6, rfl⟩

theorem XausaPrime.p1442228121348003231281922975360790820933946249627776224010841127 : Nat.Prime 1442228121348003231281922975360790820933946249627776224010841127 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 765940841621877121438907777580354124650221290067630828771866160) (trail := trail)
    XausaPrime.p21531352753833859876919919571943942373507299405775823 (by decide +kernel) (by decide +kernel) validTrail
