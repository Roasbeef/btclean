import BtcLean.Impl.ISA.RV64.VerifyKeyHashAfterOperands

/-!
  # Select the RV64 Core Boolean vector

  The Boolean comparison bit survives the two releases. The
  interpreter picks the initialized object before writing any slot.

  Checked claims:
  * The linked branch selects the exact static vector for either bit.
  * The original two-item stack has a free third slot.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

/-- The static Boolean headers selected by the equality bit. -/
def booleanVector (bit : Bool) : Word :=
  if bit then coreRV64TrueVector else coreRV64FalseVector

/-- The initialized true header points to a singleton allocation.
The false header contains three null pointers. -/
def booleanStart (bit : Bool) : Word := if bit then 0x13000 else 0

/-- The active length is one for true and zero for false. -/
def booleanLength (bit : Bool) : Word := if bit then 1 else 0

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The selected header is the linked static object for the
observed equality bit, with the exact post-initialization bounds. -/
theorem ScriptImage.boolean {script : List UInt8} (h : ScriptImage script m)
    (size : script.length ≤ 10000) (bit : Bool) :
    Core.Output.Header m (booleanVector bit) (booleanStart bit)
      (booleanStart bit + booleanLength bit) (booleanStart bit + booleanLength bit) := by
  cases bit <;> exact ⟨h.field size rfl (by decide), h.field size rfl (by decide),
    h.field size rfl (by decide)⟩

/-- The byte underlying the initialized true object is one. -/
theorem ScriptImage.trueByte {script : List UInt8} (h : ScriptImage script m)
    (size : script.length ≤ 10000) :
    readLE m 0x13000 1 = 1 := by
  have loaded : Text.Mapped 0x13000 #[1] m := h.mapped size (imageIndex 0x13000) rfl (by decide)
  have byte : m 0x13000 = 1 := loaded 0 (by decide)
  rw [readByte, byte]
  rfl

omit supplied in
/-- After the second delete, the linked branch selects the true
or false object, reloads the active end and finds a spare slot. -/
theorem selectBoolean {bit : Bool}
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (head : r 9 = sp + 56) (matchBit : r 8 = booleanLength bit)
    (stack : Core.Output.Header m (sp + 56) array (array + 48) (array + 96)) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 6270, r, m⟩ (fun t =>
      t.pc = coreRV64EvalScriptBase + 6302 ∧ t.regs 25 = array + 48 ∧
      t.regs 26 = booleanVector bit ∧ t.regs 8 = r 8 ∧
      DepthRegs r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [head, matchBit]
  refine ⟨access (by decide), ?_⟩
  rw [stack.2.1]
  cases bit <;> (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
  all_goals
    rv_window mapped ex
    rw [head]
    refine ⟨access (by decide), ?_⟩
    rw [stack.2.2, ite_eq_left (by simp)]
    refine ⟨_, .refl, rfl, rfl, rfl, matchBit, ⟨?_, rfl⟩, rfl⟩
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
