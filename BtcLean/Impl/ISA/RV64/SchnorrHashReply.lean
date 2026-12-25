import BtcLean.Impl.ISA.RV64.SchnorrHashFill
import BtcLean.Impl.ISA.RV64.SchnorrHashRequest

/-!
  # The return of a call of RV64 SignatureHashSchnorr

  The routine returns true and the signature hash exactly when BIP341
  defines one.
-/

namespace BtcLean.Impl.ISA.RV64.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Serialize
open Core.Bip341
open Hasher
open ShaReply (argument)
open Eval.WitnessHash (below)

/-- The state after the return, for the call in `s` and the reference
hash `hash`. -/
structure Reply (p : Permissions) (sp : Word) (s : State) (dst exec : Word) (i : Nat)
    (body : TxBody) (annex : Option (List UInt8)) (ext : Option ScriptPathExtension)
    (hash : Option Hash256) (u : State) : Prop where
  /-- Control is at the caller's link. -/
  pc : u.pc = s.regs 1
  /-- The frame is released. -/
  top : u.regs 2 = s.regs 2
  /-- Callee-saved registers have their values at entry. -/
  kept : ∀ j ∈ CoreSha.saved, u.regs j = s.regs j
  /-- A0 is one exactly when the hash is defined. -/
  result : u.regs 10 = if hash.isSome then 1 else 0
  /-- The buffer then holds the hash. -/
  stored : ∀ h, hash = some h → argument u.mem dst 32#64 = h.bytes
  /-- The execution data is valid for the next signature of this input. -/
  given : ExecData p.readable routine.zone sp u.mem exec i body annex ext
  /-- Only the result, the output cache and the stack block change. -/
  mem : Changes ((dst, 32) :: cache exec ++ [(sp + below.1, 4544)]) s.mem u.mem

end BtcLean.Impl.ISA.RV64.SchnorrHash
