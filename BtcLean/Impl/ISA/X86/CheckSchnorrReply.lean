import BtcLean.Impl.ISA.Core.SchnorrVerdict
import BtcLean.Impl.ISA.X86.CheckSchnorrRequest

/-!
  # The return of a call of x86-64 CheckSchnorrSignature

  The function returns true exactly when the reference accepts the
  signature. Otherwise it stores the number of the reference error.
-/

namespace BtcLean.Impl.ISA.X86.CheckSchnorr

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (CheckContext SpendError)
open BtcLean.Script.Sighash (ScriptPathExtension)
open Core (SchnorrPlaces)
open Core.Bip341 (ExecData)
open Core.SchnorrVerdict (report)
open Hasher (user)

/-- The state after the return, for the call in `s` and the verdict of the
reference. -/
structure Reply (p : Permissions) (sp : Word) (s : State) (P : SchnorrPlaces)
    (ctx : CheckContext) (annex : Option (List UInt8)) (ext : Option ScriptPathExtension)
    (verdict : Except SpendError Unit) (u : State) : Prop where
  /-- Control is at the caller's link and the registers are restored. -/
  site : CallSite (s.regs 4 + 8) s.fsBase s.regs (readLE s.mem (s.regs 4) 8) u
  /-- AL is one exactly when the reference accepts. -/
  result : (u.regs 0).truncate 8 = if verdict.isOk then 1#8 else 0#8
  /-- A failure stores the number of its error. -/
  stored : ∀ e, verdict = .error e → P.err ≠ 0 →
    readLE u.mem P.err 4 = Core.SchnorrVerdict.number e
  /-- The execution data is valid for the next signature of this input. -/
  given : ExecData (user p) block sp u.mem P.exec ctx.index ctx.tx.body annex ext
  /-- Only the error, the output cache, the marks of the signature cache and
  the stack block change. -/
  mem : Changes (report P.err verdict ++ P.spare ++ [(sp + owned.1, owned.2)])
    s.mem u.mem

end BtcLean.Impl.ISA.X86.CheckSchnorr
