import BtcLean.Impl.ISA.Core.ScriptObject
import BtcLean.Impl.ISA.RV64.CoreLegacyServe

/-!
  # The two forms of a script object on RV64

  A short script lies in its object. A longer one is behind a pointer.

  Checked claims:
  * Every script object has one of the forms.
-/

namespace BtcLean.Impl.ISA.RV64.CoreLegacy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.WitnessHash

variable {p : Permissions} {sp script data : Word} {m : Memory} {code : List UInt8}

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
