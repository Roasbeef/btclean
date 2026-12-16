import BtcLean.Impl.ISA.X86.VerifyUnlockSigLiteral

/-!
  # Concrete arguments at Core's linked EvalChecksig entry

  The interpreter received the static checker address 0x4800 and a
  separate execution-data record. This fixture establishes the address
  only. It does not install a transaction checker or prove a verdict.

  Checked claims:
  * The full locking program remains readable at the argument range.
  * The four recovered interpreter fields determine the helper arguments.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Payload.Sequence (occupied)
open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {t point sent target before : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The external program bytes at the helper still encode the same
25-byte locking script presented to the interpreter. -/
theorem Source.program (src : Source hash m) (size : hash.length = 20) :
    Core.ScriptRange m data (data + 25) (Script.payToPubKeyHashScript hash) := by
  obtain ⟨_, _, _, _, _, _, _, lock, keep⟩ := src
  rw [Spend.keyHashEncoding size]
  apply lock.program.view.after
  intro i hi
  have src : External data 25 :=
    ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
      separate (by decide) (by decide) (by decide)⟩
  have fit : i + 1 ≤ 25 := by simpa [size] using hi
  have eq := keep _ _ ⟨src.1.field i 1 fit, src.2.field i 1 fit⟩
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- This call uses the original program range, execution record, flags
and checker pointer, alongside both actual unlocking vectors. -/
structure BoundSigCall (hash signature key : List UInt8) (array ptr address : Word)
    (v u entry t : State) : Prop extends
    AtSigCall hash signature key array ptr address v u entry t where
  /-- RDX begins at the first byte of the locking program. -/
  first : t.regs 2 = data
  /-- The whole locking script is present at the actual range. -/
  view : Core.ScriptRange t.mem (t.regs 2) (t.regs 1) (Script.payToPubKeyHashScript hash)
  /-- The entire ScriptCode range is readable. -/
  readable : UserSpan permissions.readable (t.regs 2) 25
  /-- R8 is the locking interpreter's execution-data record. -/
  record : t.regs 8 = sp + 2304
  /-- R9 contains zero flags. -/
  zero : t.regs 9 = 0
  /-- The first stack argument is the fixture's checker pointer. -/
  pointer : readLE t.mem (t.regs 4 + 8) 8 = 0x4800

/-- The same reached call carries all concrete argument values. -/
theorem AtSigCall.bind (h : AtSigCall hash signature key array ptr address v u entry t)
    (before : CheckerInputs v.mem) (size : hash.length = 20) :
    BoundSigCall hash signature key array ptr address v u entry t := by
  obtain ⟨checker, record, first, flags⟩ := h.start.inputs before
  have start := h.script.1.trans first
  refine ⟨h, start, ?_, ?_, h.context.trans record, ?_, h.checker.trans checker⟩
  · rw [start, h.script.2]
    exact h.source.program size
  · rw [start]
    exact readable (by decide)
  exact h.flags.trans (congrArg (BitVec.zeroExtend 64) flags)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
