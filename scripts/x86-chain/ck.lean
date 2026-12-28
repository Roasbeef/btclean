import BtcLean.Impl.ISA.X86.Chain.CoreModel.RunsContextualCheckBlock
import Lean
open Lean Elab Command Meta

run_cmd liftTermElabM do
  let env ← getEnv
  for (n, _) in env.constants.map₁.toList do
    if let some s := env.getProjectionFnInfo? n then
      if (`BtcLean.Impl.ISA).isPrefixOf n && ((toString n).splitOn "Chain").length > 1 then
        let c ← getConstInfo n
        let t := c.type
        let extra ← forallTelescope t fun xs _ => do
          let mut out := #[]
          for x in xs[s.numParams+1:] do
            let d ← x.fvarId!.getDecl
            if d.binderInfo == .implicit then out := out.push (d.userName)
          return out
        if extra.size > 0 then logInfo m!"{n} {extra}"
