import SailExecuteReturnText

/-!
  # Executable images after the final push

  The caller's live code remains mapped at the final depth check.
  Both runtime conversions preserve these images outside the old
  constructor frame.

  Checked claims:
  * The constructor inputs and retained bytes establish the mapping.
  * The live regions used by each runtime response cover every image.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

open NewEngine (Setup StackSetup ParserImage)
open Execute (Images DropImages CheckImages)
open Core.Heap (Preserved)

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word} {old : Word}

/-- The executable intervals are certified and covered by every
runtime response that protects the caller's original text. -/
def ReturnText (p : Permissions) (live : Word → Prop) (old : Word) (m : Memory) : Prop :=
  Loaded p ReturnImages m ∧
    ∀ protect : Word → Prop,
      (∀ a n, Span live a n → DisjointRead old 296 a n → Span protect a n) →
      ∀ a code, ReturnImages a code → Span protect a code.size

/-- All images needed for the final depth check and both return
paths remain mapped at the checkpoint after the final dispatch. -/
theorem return_text (env : Setup p live old m) (support : StackSetup p live old m)
    (image : ParserImage p live m old (r 27)) (images : Images p live old m)
    (op : NewEngine.Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : NewEngine.Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (kept : Preserved live old 296 m heap) :
    ReturnText p live old heap := by
  constructor
  · intro a code member
    have load {b : Word} {text : Array (BitVec 8)}
        (h : NewEngine.Loaded live old m b text (TextAccess p b text.size))
        (mem : ReturnImages b text) : TextAccess p b text.size ∧ Text.Mapped b text heap ∧
          ∃ fuel, everyHalfword text 0 fuel = true :=
      ⟨h.2.1, (h.after kept).1, return_fetches mem⟩
    cases member
    · exact execute_loaded env support image images op dispatch kept _ _ ‹_›
    · exact load drop.method .drop
    · exact load drop.jump .jump
    · exact load drop.convert .convert
    · exact load checks.check .check
    · exact load checks.pop .pop
    · exact load checks.nip .nip
  intro protect regions a code member
  have safe {b : Word} {text : Array (BitVec 8)}
      (h : NewEngine.Loaded live old m b text (TextAccess p b text.size)) :
      Span protect b text.size :=
    regions _ _ h.2.2.1 h.2.2.2
  cases member
  · exact execute_safe env support image images op dispatch regions _ _ ‹_›
  · exact safe drop.method
  · exact safe drop.jump
  · exact safe drop.convert
  · exact safe checks.check
  · exact safe checks.pop
  · exact safe checks.nip

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.return_text

end BtcLean.Impl.ISA.RV64.SailCheck
