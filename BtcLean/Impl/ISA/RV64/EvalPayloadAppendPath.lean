import BtcLean.Impl.ISA.RV64.EvalPayloadAppendLive

/-!
  # Reaching the second RV64 insertion with the original linked images

  Earlier heap responses may update any unprotected memory.
  The old reader can even be released on the second read. The
  live executable spans survive both choices of reader path.

  Checked claims:
  * The first allocation, insertion and second read use one responder.
  * Every live executable span remains mapped at the second insertion.
  * Protected external data outside the writes retains its initial bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap : Memory} {s t u v : State} {cap n k : Nat}
  {token item : Script.Token} {op next : UInt8} {tail rest suffix bytes : List UInt8}

/-- The actual allocation and first insertion lead to the next
reader call and its return, including any replacement of the buffer. -/
def ReachedAppend (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp buf fresh ptr dest : Word) (n k : Nat) (s t : State) : Prop :=
  ∃ entry copied loop call,
    Allocated p live response base sp buf n s entry ∧
    Insertion p live response base fn sp buf fresh ptr n entry copied ∧
    Heap.Fresh live p.readable p.writable 0 0 buf n ∧
    StackMove.Allocation (withBuffer live buf n) p fresh ∧
    Heap.Fresh (StackCopy.withHeader (withBuffer live buf n) fresh)
      p.readable p.writable 0 0 ptr n ∧
    CheckedTrace p copied loop ∧ loop.pc = base + 372 ∧
    CheckedTrace p loop call ∧ ReaderCall base loop.regs loop.mem call ∧
    SecondPath p (withStack live fresh ptr n) response base sp buf n dest k call t

/-- An executable span that was live on entry still contains the
same code after both reads and the second dispatch. -/
theorem ReachedAppend.mapped {code : Array (BitVec 8)}
    (path : ReachedAppend p live response base fn sp buf fresh ptr dest n k s t)
    (steps : CheckedTrace p t u)
    (image : Text.Mapped a code s.mem) (ex : TextAccess p a code.size)
    (span : Span live a code.size) : Text.Mapped a code u.mem := by
  obtain ⟨_, _, _, _, first, calls, _, _, _, trace, _, invoke, _, read⟩ := path
  have before := CheckedTrace.mapped (trace.trans invoke)
    (calls.mapped (first.mapped image ex span) ex span) ex.2
  exact steps.mapped (read.mapped before ex (priorStack fresh ptr n span)) ex.2

/-- Each protected byte of a table outside the interpreter, helper,
status and stack writes retains its initial value. -/
theorem CopiedReads.mapped {code : Array (BitVec 8)}
    (kept : CopiedReads live r sp m heap)
    (span : Span live a code.size) (low : DisjointRead (sp + -112) 112 a code.size)
    (safe : Numeric.SeparateData r sp a code.size) (stack : DisjointRead (r 10) 24 a code.size)
    (image : Text.Mapped a code m) : Text.Mapped a code heap := by
  intro i hi
  have eq := kept.field span low safe stack i 1 (by omega)
  rw [readByte, readByte] at eq
  apply Eq.trans _ (image i hi)
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.RV64.Eval.Payload
