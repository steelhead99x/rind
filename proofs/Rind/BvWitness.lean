module
public import Rind.BvAxioms
public meta section

open Lean Elab Command rind.witness in
/-- `#check_witness` for a witness that reaches a `bv_decide` proof the theorem does not, such as
the hundreds behind an instruction model. Names no certificate, as `#bv_axioms` does for a theorem,
but checks each one's shape, and lists every other axiom the witness adds. -/
elab "#bv_witness " id:ident " using " proofId:ident extras:(witness_axioms)? : command => do
  let named ← match extras with
    | some stx => let `(witness_axioms| with [$ids:ident,*]) := stx | throwUnsupportedSyntax
                  pure ids.getElems
    | none => pure #[]
  let thm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let proof ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo proofId
  let env := (← getEnv).setExporting false
  let own ← liftCoreM <| collectAxioms thm
  let certs := (← liftCoreM <| collectAxioms proof).filter fun a => rind.isBvAxiom env a && !own.contains a
  if certs.isEmpty then throwErrorAt proofId "{proof} adds no bv_decide axiom: use #check_witness"
  let before := (← get).messages
  modify ({ · with messages := {} })
  let all := named ++ certs.map mkIdent
  elabCommand (← `(#check_witness $id using $proofId with [$all,*]))
  let checked := (← get).messages
  modify ({ · with messages := before })
  if checked.hasErrors then
    modify fun s => { s with messages := s.messages ++ checked }
  else
    let facts ← liftTermElabM do
      Meta.forallTelescope (← getConstInfo proof).type fun args _ =>
        args.mapM fun arg => do addMessageContext (toMessageData (← outsideFact (← Meta.inferType arg)))
    let others ← named.mapM fun id => liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    logInfo m!"{proof} witnesses {thm}; outside facts: {facts.toList}; additional axioms: {others.toList} and bv_decide's"

end
