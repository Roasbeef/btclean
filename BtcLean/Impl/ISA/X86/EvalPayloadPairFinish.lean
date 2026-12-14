import BtcLean.Impl.ISA.Spend.PushSequence
import BtcLean.Impl.ISA.X86.EvalPayloadPairResult

/-!
  # Completing the last x86-64 iteration at depth two

  The checked stack-helper return supplies the caller state.
  At the end of the script the depth check leads to one sized
  delete and the interpreter's public RET. No truth test occurs
  in this path through EvalScript.

  Checked claims:
  * The reader is released at its full capacity, and the machine
    restores the caller and returns true with both stack items.
  * The two stack elements match the independent base evaluator,
    whose list starts at the top of the stack.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation afterMove)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base bias fn sp low fs err ret data stop canary cursor a : Word}
  {buf fresh ptr dest array address : Word} {op next : UInt8} {token item : Script.Token}
  {tail rest bytes payload : List UInt8} {n k j cap : Nat} {s t u v w : State}
  {response : State → Option State}

/-- A true interpreter return restores the caller and leaves both
stack items, with the second item on top. -/
def PairSuccess (live : Word → Prop) (r : Nat → Word) (sp low fs err ret ptr array address : Word)
    (bytes payload : List UInt8) (m : Memory) (t : State) : Prop :=
  t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = 1 ∧
    PairResult live r sp low err ptr array address bytes payload m t.mem

/-- From the linked return after insertion of the final token, the
interpreter checks depth two and reaches the reader release at its
capacity before returning true with both stack items intact. -/
theorem Installed.finish
    (state : Installed p live base sp low fs err ret stop cursor dest ptr array address
      cap r bytes item m w)
    (env : Inputs p live m r base sp low fs err canary data k)
    (frame : ExitFrame p heap base sp fs ret err r)
    (endAt : cursor + word item.byteSize = stop)
    (first : DataAllocation live p ptr bytes.length)
    (reader : DataAllocation (withBuffer live ptr bytes.length) p dest cap)
    (larger : DataAllocation (keeping live ptr dest bytes.length cap) p array 48)
    (second : DataAllocation (withBuffer (keeping live ptr dest bytes.length cap) array 48)
      p address item.data.length)
    (runtime : Releases p (retainedPair live low ptr array address bytes.length item.data.length)
      response base sp dest cap w) :
    ∃ back, ViaDelete p (retainedPair live low ptr array address bytes.length item.data.length)
      response base sp dest cap w back ∧
      Returns p back (PairSuccess live r sp low fs err ret ptr array address bytes
        item.data m) := by
  have call : (⟨base + 1094 + 1017, w.regs, w.flags, w.mem, fs⟩ : State) = w := by
    rw [← state.pc, ← state.fsBase]
  rw [← call] at runtime
  have final := state.cursor.trans (endAt.trans state.last.symm)
  have limit := state.reader.1.2.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at limit
  obtain ⟨back, via, before, after, path, dec, step, caller, thread, abi, yes, stable⟩ :=
    finishBounded (count := 2) (f := w.flags) (out := w.mem) (regs := w.regs) (n := cap)
      (fresh := array) (limit := array + 48) (buf := dest)
      (fun _ _ => pairPrior ptr array address bytes.length item.data.length)
      env frame state.text state.delete state.saved state.top state.bp state.stack
      state.slot state.one state.alt state.endAlt state.active state.depth final
      state.header (by decide) state.reader.1.1 reader.1.1 limit runtime
  rw [call] at via
  exact ⟨back, via, before, after, path, dec, step, caller, thread, abi, yes,
    state.pairResult env first reader larger second stable⟩

open BtcLean.Script in
/-- With two complete nonempty pushes the independent evaluator gives
the second payload first, matching the final two linked stack slots. -/
theorem PairSuccess.refines
    (ok : PairSuccess live r sp low fs err ret ptr array address token.data item.data m t)
    (parse : Token.read op tail = some (token, next :: rest))
    (readNext : Token.read next rest = some (item, []))
    (small : (op :: tail).length ≤ 10000)
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520)
    (positive : 0 < item.data.length) (limit : item.data.length ≤ 520)
    (flags : Script.Flags) (checker : SignatureChecker) :
    Script.eval flags .base checker 0 (op :: tail) [] = .ok [item.data, token.data] ∧
      Output.Header t.mem (r 7) array (array + 48) (array + 48) ∧
      Output.Holds t.mem array ptr (ptr + word token.data.length) token.data ∧
      Output.Holds t.mem (array + 24) address (address + word item.data.length) item.data := by
  have seq : Spend.PushSequence (op :: tail) [token, item] :=
    .cons parse pos size (.cons readNext positive limit .nil)
  obtain ⟨_, _, _, _, header, first, second, _⟩ := ok
  exact ⟨Spend.eval_pushSequence flags checker seq small (by simp), header, first, second⟩

end BtcLean.Impl.ISA.X86.Eval.Payload
