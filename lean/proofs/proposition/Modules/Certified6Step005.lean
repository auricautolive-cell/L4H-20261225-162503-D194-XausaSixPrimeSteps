import Certified6Step004
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 1847494223446792139272143331437174727571642290002333590734348872613
private def curveA : Nat := 0
private def curveB : Nat := 1436867205042105968436709882532843397613791191450898444668136974951
private def baseX : Nat := 1332760160593412524850396520507195240023180863773695687966361727421
private def baseY : Nat := 418703660130305958012319121225842870906491929727197103124238869228
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 210812946062826202430198255971010656944456250030011187352340753644 1792728869930747007238837933662162576129009550848182467157379409618

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 229760) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 1372227483986085294663208944459965203587813659088330162109348156392 1497169205741864175149368183437371219876997713497634433329435545560

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 839291266) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .affine 97720074977637501123120978397215759082309644194286524929452440044 382971229373679430744531717155126947197120280021191056367037866339

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 7219418) = some checkpoint3 :=
  by decide +kernel

private def checkpoint4 : Point :=
  .affine 586023457068373042895968295811947081995388337996460993142267304946 680230481140345383171211578904352625874693754947385966936594174020

private theorem step4 :
  runChunk candidate curveA curveB basePoint checkpoint3 (32, 2655468382) = some checkpoint4 :=
  by decide +kernel

private def checkpoint5 : Point :=
  .affine 156257411971238759820941951339313134970128988940414535133142316023 613949811865986839183864677628465003760330820411840812665473655187

private theorem step5 :
  runChunk candidate curveA curveB basePoint checkpoint4 (32, 1578407176) = some checkpoint5 :=
  by decide +kernel

private def checkpoint6 : Point :=
  .affine 1313927139268410610536574263779186944339942518290864453059002299705 1445426475370025690066458179315502496085760110158013174735278033196

private theorem step6 :
  runChunk candidate curveA curveB basePoint checkpoint5 (32, 2359229465) = some checkpoint6 :=
  by decide +kernel

private def checkpoint7 : Point :=
  .infinity

private theorem step7 :
  runChunk candidate curveA curveB basePoint checkpoint6 (32, 790506535) = some checkpoint7 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 229760, checkpoint1),
    (32, 839291266, checkpoint2),
    (32, 7219418, checkpoint3),
    (32, 2655468382, checkpoint4),
    (32, 1578407176, checkpoint5),
    (32, 2359229465, checkpoint6),
    (32, 790506535, checkpoint7)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, step4, step5, step6, step7, rfl⟩

theorem XausaPrime.p1847494223446792139272143331437174727571642290002333590734348872613 : Nat.Prime 1847494223446792139272143331437174727571642290002333590734348872613 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 705693840861128127602729609569336443119509648532373169613852442989) (trail := trail)
    XausaPrime.p1442228121348003231281922975360790820933946249627776224010841127 (by decide +kernel) (by decide +kernel) validTrail
