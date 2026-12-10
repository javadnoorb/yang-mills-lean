import YangMillsTarget
/-! Axiom audit of the snapshot (not part of the snapshot; run by recheck_snapshot.sh).
For EVERY constant declared in a `YangMillsTarget.*` module: collect its axioms; any axiom other than
propext, Classical.choice, Quot.sound is reported as NONSTANDARD (sorryAx included). Every theorem is listed with
its axioms. -/
open Lean Elab Command

elab "#ym_axiom_audit" : command => do
  let env ← getEnv
  let std : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut nConst := 0
  let mut nThm := 0
  let mut nBad := 0
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`YangMillsTarget).isPrefixOf mod do continue
    let data := env.header.moduleData[i]!
    logInfo m!"MODULE {mod}: {data.constNames.size} constants"
    for n in data.constNames do
      let some ci := env.find? n | continue
      nConst := nConst + 1
      let axs ← collectAxioms n
      let bad := axs.filter (fun a => !std.contains a)
      if !bad.isEmpty then
        nBad := nBad + 1
        logInfo m!"NONSTANDARD {mod} {n}: {bad}"
      if ci matches .thmInfo _ then
        nThm := nThm + 1
        unless n.isInternal do
          logInfo m!"AX {mod} {n}: {axs}"
  logInfo m!"AXIOM_AUDIT constants={nConst} theorems={nThm} nonstandard={nBad}"

#ym_axiom_audit

-- The statement and the named controls, the standard way.
#print axioms YangMills.MillenniumYangMills
#print axioms YangMills.IsYangMills
#print axioms YangMills.Controls.not_of_connected_zero
#print axioms YangMills.Controls.not_of_wick
#print axioms YangMills.Controls.finrank_pos_of_isSimple
#print axioms YangMills.Controls.OrderOfLimits.valid_iff
#print axioms YangMills.Controls.OrderOfLimits.millennium_of_torusOnly
#print axioms YangMills.Controls.OrderOfLimits.blind_not_validIn
#print axioms YangMills.Controls.OrderOfLimits.orders_differ
#print axioms YangMills.Controls.OrderOfLimits.orders_differ_converse
#print axioms YangMills.Controls.OrderOfLimits.volumeSubsequence_mutant
#print axioms YangMills.Controls.OrderOfLimits.spacingSubsequence_mutant
#print axioms YangMills.Controls.OrderOfLimits.convergesVF_congr_needs_limit
#print axioms YangMills.Controls.ConnectedGroups.su2Connected
#print axioms YangMills.Controls.ConnectedGroups.hypothesesSatisfiable
#print axioms YangMills.Controls.ConnectedGroups.connectednessRestricts

-- Statement match for the connected-group controls (the theorems prove the reviewed Props).
example : YangMills.Controls.ConnectedGroups.SU2Connected := YangMills.Controls.ConnectedGroups.su2Connected
example : YangMills.Controls.ConnectedGroups.HypothesesSatisfiable :=
  YangMills.Controls.ConnectedGroups.hypothesesSatisfiable
example : YangMills.Controls.ConnectedGroups.ConnectednessRestricts :=
  YangMills.Controls.ConnectedGroups.connectednessRestricts
#print axioms YangMills.Controls.ShortDistance.not_stressTwoPoint_mutant
#print axioms YangMills.Controls.ShortDistance.stressTwoPoint_half_mutant
#print axioms YangMills.Controls.ShortDistance.stressTwoPoint_256_mutant
#print axioms YangMills.Controls.ShortDistance.traceNLO_half_mutant
#print axioms YangMills.Controls.ShortDistance.traceNLO_sign_mutant
#print axioms YangMills.Controls.ShortDistance.traceNLO_zero_mutant
#print axioms YangMills.Controls.ShortDistance.IsYangMills.toBase
