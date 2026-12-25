import BtcLean.Impl.ISA.Core.SchnorrVerdict
import BtcLean.Impl.ISA.RV64.CheckSchnorrRequest

/-!
  # The return of a call of RV64 CheckSchnorrSignature

  The function returns true exactly when the reference accepts the
  signature. Otherwise it stores the number of the reference error.
-/

namespace BtcLean.Impl.ISA.RV64.CheckSchnorr

open BtcLean.Impl.Btcd.RiscV (Word State readLE)
open BtcLean.Script (SpendContext SpendError)
open BtcLean.Script.Sighash (ScriptPathExtension)
open Core (SchnorrPlaces outputCache)
open Core.Bip341 (ExecData)

/-- The place for the error is written only after a failure. -/
def report (err : Word) (verdict : Except SpendError Unit) : List (Word × Nat) :=
  if err = 0 then [] else
    match verdict with
    | .ok _ => []
    | .error _ => [(err, 4)]

/-- The state after the return, for the call in `s` and the verdict of the
reference. -/
structure Reply (p : Permissions) (sp : Word) (s : State) (P : SchnorrPlaces)
    (ctx : SpendContext) (annex : Option (List UInt8)) (ext : Option ScriptPathExtension)
    (verdict : Except SpendError Unit) (u : State) : Prop where
  /-- Control is at the caller's link. -/
  pc : u.pc = s.regs 1
  /-- The frame is released. -/
  top : u.regs 2 = s.regs 2
  /-- Callee-saved registers have their values at entry. -/
  kept : ∀ j ∈ CoreSha.saved, u.regs j = s.regs j
  /-- A0 is one exactly when the reference accepts. -/
  result : u.regs 10 = if verdict.isOk then 1 else 0
  /-- A failure stores the number of its error. -/
  stored : ∀ e, verdict = .error e → P.err ≠ 0 →
    readLE u.mem P.err 4 = Core.SchnorrVerdict.number e
  /-- The execution data is valid for the next signature of this input. -/
  given : ExecData p.readable block sp u.mem P.exec ctx.index ctx.tx.body annex ext
  /-- Only the error, the output cache and the stack block change. -/
  mem : Changes (report P.err verdict ++ outputCache P.exec ++ [(sp + block.1, block.2)])
    s.mem u.mem

end BtcLean.Impl.ISA.RV64.CheckSchnorr
