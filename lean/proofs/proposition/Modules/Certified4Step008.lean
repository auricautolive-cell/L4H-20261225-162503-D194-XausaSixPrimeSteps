import Certified4Step007
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 12201100144976310897247141378445944687422633732331550109485407049
private def curveA : Nat := 7315485636950368130161771388231408793896764629491453367673573630
private def curveB : Nat := 0
private def baseX : Nat := 8886146877517288758062212694504029711764891149145874863726751292
private def baseY : Nat := 8801610575190093814470773184154920208828768270933596674526288818
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 10066761851433193693173329835884710391402588773177107665290613988 11471055665776328503140721852640850411797015824425470562520904417

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 2) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 7604959730539591443882934057770835123155463766193221978519394111 7559882424574431874954002876420845760909324591835349814137770011

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 3983081023) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .affine 2120989873398742131379710033007134343868902424927406304424768638 11258123436552391960450252608591601530472055034821625407286385922

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 818288213) = some checkpoint3 :=
  by decide +kernel

private def checkpoint4 : Point :=
  .affine 6556953584791360165220595410181611792088739333348953148423322836 6148869928575652643588150047040203266825067069566234252935925213

private theorem step4 :
  runChunk candidate curveA curveB basePoint checkpoint3 (32, 55311810) = some checkpoint4 :=
  by decide +kernel

private def checkpoint5 : Point :=
  .affine 9021437747451069894737825711948375914777979603707995582119119068 12044880320148909490031729364295328559623105991975798888354584732

private theorem step5 :
  runChunk candidate curveA curveB basePoint checkpoint4 (32, 998738402) = some checkpoint5 :=
  by decide +kernel

private def checkpoint6 : Point :=
  .affine 8778314765213877256397792958354076936380803672533087449928977606 5939309165545608486799036383797151216959817706282223495967812159

private theorem step6 :
  runChunk candidate curveA curveB basePoint checkpoint5 (32, 2198177232) = some checkpoint6 :=
  by decide +kernel

private def checkpoint7 : Point :=
  .infinity

private theorem step7 :
  runChunk candidate curveA curveB basePoint checkpoint6 (32, 3986849221) = some checkpoint7 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 2, checkpoint1),
    (32, 3983081023, checkpoint2),
    (32, 818288213, checkpoint3),
    (32, 55311810, checkpoint4),
    (32, 998738402, checkpoint5),
    (32, 2198177232, checkpoint6),
    (32, 3986849221, checkpoint7)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, step4, step5, step6, step7, rfl⟩

theorem XausaPrime.p12201100144976310897247141378445944687422633732331550109485407049 : Nat.Prime 12201100144976310897247141378445944687422633732331550109485407049 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 7929421481725747481164013536280824542185508023538638396661096932) (trail := trail)
    XausaPrime.p18375482907787958362571524452920961452396780626733416218053 (by decide +kernel) (by decide +kernel) validTrail
