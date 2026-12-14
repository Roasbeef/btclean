import BtcLean.Impl.ISA.RV64.EvalPayloadPairReturn
import BtcLean.Impl.ISA.RV64.EvalPayloadFullItems
import BtcLean.Impl.ISA.RV64.EvalPayloadFullLoop
import BtcLean.Impl.ISA.Core.StackItemsBuffer
import BtcLean.Impl.ISA.Spend.PushSequence

/-!
  # The RV64 interpreter interface for nonempty pushes

  The caller supplies the linked image, readable script and empty
  stack. Each insertion may either reuse spare capacity or move
  the existing stack. The result describes only the occupied
  slots but accounts for the whole allocation.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}

/-- Static resources at EvalScript entry, including the constants for
stack growth and the resolved copy import for any bulk transfers. -/
structure Setup (p : Permissions) (live : Word → Prop) (m : Memory) (r : Nat → Word)
    (bias fn sp guard canary data stop : Word) (program : List UInt8) : Prop where
  /-- The program representation describes the original script. -/
  prog : Program p m (bias + coreRV64EvalScriptBase) sp guard canary r data stop program
  /-- The reader can access its linked instructions and the supplied data. -/
  env : Inputs p live m (bias + coreRV64EvalScriptBase) sp guard data program.length
  /-- The stack starts empty with a reserved caller and helper frame. -/
  copy : Eval.Copy.Inputs p live m r (bias + coreRV64EvalScriptBase) sp guard canary
  /-- The maximum allocation size survives the reader and helper calls. -/
  maximum : Span live (bias + coreRV64EvalScriptBase + -0x4b752 + 0x2f9a5a#64)
    coreRV64VectorMax.size
  /-- The size factors and limit are mapped outside the stack object. -/
  tables : AppendTables p live m (bias + coreRV64EvalScriptBase) sp r
  /-- Every original byte is readable. -/
  readable : Span p.readable data program.length
  /-- The full script is within the base size limit. -/
  small : program.length ≤ 10000
  /-- The interpreter does not impose minimal data encoding. -/
  off : r 12 &&& 64 = 0
  /-- The script object remains live. -/
  object : Span live (r 11) 32
  /-- The helper does not spill over the script object. -/
  low : DisjointRead (sp + -112) 112 (r 11) 32
  /-- The script object is separate from the stack object. -/
  stack : DisjointRead (r 10) 24 (r 11) 32
  /-- No publication clobbers script bytes. -/
  away : DisjointRead (r 10) 24 data program.length
  /-- A multibyte payload uses the resolved library import. -/
  loader : ∀ token ∈ Script.Token.readAll program, AppendLibrary p live bias fn sp r m
    token.data.length

/-- EvalScript returns success with one occupied header per payload,
in script order. Its remaining writes agree with the caller model. -/
def Success (p : Permissions) (live : Word → Prop) (r : Nat → Word)
    (sp array : Word) (capacity : Nat) (items : Items) (m : Memory) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 1 ∧ items.length ≤ capacity ∧
    Output.Header t.mem (r 10) array (array + word (24 * items.length))
      (array + word (24 * capacity)) ∧
    Appended p live t.mem array capacity items ∧ Eval.Copy.Effects live r sp m t.mem

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
