import MaureyChecks
import MaureyCovariance
import MaureyDistortion
import MaureyFrames
import MaureyGroups
import MaureyLogOptimizer
import MaureyMoments
import MaureyOptimizerSlots
import MaureySection5
import MaureyShifts
import MaureySignDistortion
import MaureySignSpatial
import MaureySignTests
import MaureySlotPairing
import MaureyTrials
import MaureyVariableSignSystem
import MaureyVariance
import Lean
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let names : Array Name := #[`MaureyChecks, `MaureyCovariance, `MaureyDistortion, `MaureyFrames, `MaureyGroups, `MaureyLogOptimizer, `MaureyMoments, `MaureyOptimizerSlots, `MaureySection5, `MaureyShifts, `MaureySignDistortion, `MaureySignSpatial, `MaureySignTests, `MaureySlotPairing, `MaureyTrials, `MaureyVariableSignSystem, `MaureyVariance]
  let ok : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total := 0
  for m in names do
    let some i := env.header.moduleNames.idxOf? m
        | throwError "Module absent {m}"
    let mut count := 0
    for n in env.header.moduleData[i]!.constNames do
      let some ci := env.find? n | throwError "Declaration absent {m} {n}"
      if ci.isTheorem then
        let ax ← collectAxioms n
        if ax.any (fun a => !ok.contains a) then
          throwError "Unexpected axiom for {n} in {m} {ax}"
        IO.println s!"THEOREM {m} {n} {ax}"
        count := count + 1
    IO.println s!"CHECKED {m} {count}"
    total := total + count
  if total = 0 then throwError "No theorems"
  IO.println s!"PASS {names.size} {total}"
