import Certified4Step006
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 18375482907787958362571524452920961452396780626733416218053
private def curveA : Nat := 18375482907787958362571524452920961452396780626733416218052
private def curveB : Nat := 0
private def baseX : Nat := 14210390058019608242133265943680885138581244722898012162992
private def baseY : Nat := 10179928744571575845484856928707885981450434606288288902298
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 6221342125691443596985761470331510175457140298470041382935 17829070149047419527808316909244899290285970295945275260843

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 1571626951) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 14485865552661089048508638137017946039453493310460631055193 16146877180507823647086435031267630855666879270834363904189

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 3860382410) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .affine 12925441541490580442037684113973009252280537453259411176003 295509255475332602731795901289467825437800848899423653130

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 2691268535) = some checkpoint3 :=
  by decide +kernel

private def checkpoint4 : Point :=
  .affine 15654503613124432333951915550214940394590486388087213902793 18147609521010313532166456858445164160582080209096129027408

private theorem step4 :
  runChunk candidate curveA curveB basePoint checkpoint3 (32, 3658086637) = some checkpoint4 :=
  by decide +kernel

private def checkpoint5 : Point :=
  .affine 10878985440929236266614235613271049688296052866614110122195 15282032632890643134061477277021581324304236768197679681192

private theorem step5 :
  runChunk candidate curveA curveB basePoint checkpoint4 (32, 669490305) = some checkpoint5 :=
  by decide +kernel

private def checkpoint6 : Point :=
  .infinity

private theorem step6 :
  runChunk candidate curveA curveB basePoint checkpoint5 (32, 996647773) = some checkpoint6 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 1571626951, checkpoint1),
    (32, 3860382410, checkpoint2),
    (32, 2691268535, checkpoint3),
    (32, 3658086637, checkpoint4),
    (32, 669490305, checkpoint5),
    (32, 996647773, checkpoint6)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, step4, step5, step6, rfl⟩

theorem XausaPrime.p18375482907787958362571524452920961452396780626733416218053 : Nat.Prime 18375482907787958362571524452920961452396780626733416218053 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 4593870726946989590642881113230240363099195156683354054513) (trail := trail)
    XausaPrime.p2296935363473494795321440556581261832438373355711541781341 (by decide +kernel) (by decide +kernel) validTrail
