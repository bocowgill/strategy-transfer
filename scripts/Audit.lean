module

import Solution
import all ChessPerfectPlay.StrategyTransfer.Composition
import all ChessPerfectPlay.StrategyTransfer.Kernel
import all ChessPerfectPlay.StrategyTransfer.Pace
import all ChessPerfectPlay.StrategyTransfer.Publication
import all ChessPerfectPlay.StrategyTransfer.Repair
import all ChessPerfectPlay.StrategyTransfer.Sharp
import all ChessPerfectPlay.StrategyTransfer.Steal
import all ChessPerfectPlay.StrategyTransfer.Time
import Lean.Util.CollectAxioms

/-! Check all constants of the standalone proof modules, including generated
declarations, and print the exact dependencies of the submitted targets. -/

open Lean in
run_cmd do
  let env ← getEnv
  let mut mods := 0
  let mut count := 0
  let mut proofs := 0
  let mut used : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !(`ChessPerfectPlay.StrategyTransfer).isPrefixOf mod then continue
    mods := mods + 1
    for decl in data.constants do
      count := count + 1
      if let .axiomInfo _ := decl then throwError "New axiom {decl.name}"
      let deps ← collectAxioms decl.name
      for ax in deps do
        unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
          throwError "Unexpected axiom {ax} for {decl.name}"
        unless used.contains ax do used := used.push ax
      if let .thmInfo _ := decl then proofs := proofs + 1
  unless mods == 8 && proofs > 0 do throwError "Audit scope failure"
  IO.println s!"PASS {mods} modules, {count} constants including {proofs} theorem constants, dependencies {used}"

#print axioms StrategyTransfer.safe_iff_controlledInvariant
#print axioms StrategyTransfer.goal_or_goal
#print axioms StrategyTransfer.TransferCertificate.time
#print axioms StrategyTransfer.TransferCertificate.strict_time
#print axioms StrategyTransfer.capped_iff
#print axioms StrategyTransfer.strict_capped_iff
#print axioms StrategyTransfer.TransferCertificate.comp
#print axioms StrategyTransfer.Capped.comp
#print axioms StrategyTransfer.TransferCertificate.capped
#print axioms StrategyTransfer.sharp_countdown
#print axioms StrategyTransfer.TransferCertificate.transfers
#print axioms StrategyTransfer.steal_cert
#print axioms StrategyTransfer.strict_fork_time
#print axioms StrategyTransfer.Repair.compile
#print axioms StrategyTransfer.Repair.lift
#print axioms StrategyTransfer.Repair.cap
