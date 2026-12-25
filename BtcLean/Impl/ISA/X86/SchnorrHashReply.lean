import BtcLean.Impl.ISA.X86.SchnorrHashFill
import BtcLean.Impl.ISA.X86.SchnorrHashRequest

/-!
  # The return of a call of x86-64 SignatureHashSchnorr

  The routine returns true and the signature hash exactly when BIP341
  defines one.
-/

namespace BtcLean.Impl.ISA.X86.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Serialize
open Core.Bip341
open Hasher
open ShaReply (argument)
open Eval.WitnessHash (below saved)

/-- The state after the return, for the call in `s` and the reference
hash `hash`. -/
structure Reply (p : Permissions) (sp : Word) (s : State) (dst exec : Word) (i : Nat)
    (body : TxBody) (annex : Option (List UInt8)) (ext : Option ScriptPathExtension)
    (hash : Option Hash256) (u : State) : Prop where
  /-- Control is at the caller's link. -/
  pc : u.pc = readLE s.mem (s.regs 4) 8
  /-- The frame and the link are released. -/
  top : u.regs 4 = s.regs 4 + 8
  /-- Callee-saved registers have their values at entry. -/
  kept : ∀ j ∈ saved, u.regs j = s.regs j
  /-- The thread base is unchanged. -/
  tls : u.fsBase = s.fsBase
  /-- The direction flag is clear. -/
  direction : u.directionFlag = false
  /-- RAX is one exactly when the hash is defined. -/
  result : u.regs 0 = if hash.isSome then 1 else 0
  /-- The buffer then holds the hash. -/
  stored : ∀ h, hash = some h → argument u.mem dst 32#64 = h.bytes
  /-- The execution data is valid for the next signature of this input. -/
  given : ExecData (user p) routine.zone sp u.mem exec i body annex ext
  /-- Only the result, the output cache and the stack block change. -/
  mem : Changes ((dst, 32) :: cache exec ++ [(sp + below.1, 4528)]) s.mem u.mem

end BtcLean.Impl.ISA.X86.SchnorrHash
