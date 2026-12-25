import BtcLean.Impl.ISA.Core.ScriptObject
import BtcLean.Impl.ISA.RV64.CoreLegacyServe
import BtcLean.Impl.ISA.RV64.CoreReader
import BtcLean.Impl.ISA.RV64.CoreWalk
import BtcLean.Impl.ISA.X86.CountTests

/-!
  # The record `Form`

  The object is inline or external as `ext` says.

  Checked claims:
  * The stack block in the form used by the walk tactics.
  * Every script object has one of the forms.
-/

namespace BtcLean.Impl.ISA.RV64.CoreLegacy

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages (coreRV64GetOpBase)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Service saved)
open Eval.WitnessHash
open CoreSpend (Room Calling field_access first_access)
open X86 (Counts.low Counts.value Counts.signed Counts.add Counts.same)

set_option maxRecDepth 65536

variable {p : Permissions} {sp script tx data gp tp : Word} {m : Memory} {r : Nat → Word}
  {i j : Nat} {ext : Bool} {code : List UInt8} {cnt : Nat}

/-- The stack block in the form used by the walk tactics. -/
theorem stackRoom (h : Env p sp m) : Room p 4096 832 0 sp := by
  have eq : sp - BitVec.ofNat 64 4096 = sp + below.1 := below_eq sp
  exact ⟨h.aligned, eq ▸ h.read, eq ▸ h.write⟩

/-- A script object that SignatureHash reads. -/
abbrev Script (p : Permissions) (sp : Word) := Core.ScriptObject p.readable zone sp

/-- The size field of a script with `n` bytes. -/
def sizeOf (ext : Bool) (n : Nat) : Nat := if ext then n + 29 else n

/-- The object is inline or external as `ext` says. -/
structure Form (m : Memory) (script data : Word) (n : Nat) (ext : Bool) : Prop where
  /-- The size field. -/
  size : readLE m (script + 28#64) 4 = word (sizeOf ext n)
  /-- An inline script lies in the object. -/
  inline : ext = false → n ≤ 28 ∧ script = data
  /-- An external script is behind a pointer. -/
  external : ext = true → readLE m script 8 = data

/-- Every script object has one of the forms. -/
theorem script_form (h : Script p sp m script data code) :
    ∃ ext, Form m script data code.length ext := by
  rcases h.form with ⟨size, le, eq⟩ | ⟨size, base⟩
  · exact ⟨false, size, fun _ => ⟨le, eq⟩, by simp⟩
  · exact ⟨true, size, by simp, fun _ => base⟩

end BtcLean.Impl.ISA.RV64.CoreLegacy
