import BtcLean.Impl.ISA.X86.VerifyNullHashKeep
import BtcLean.Impl.ISA.X86.VerifyUnlockLiteralSource

/-!
  # Caller memory for the actual null-signature interpreter

  The null signature stays in the original first slot. The key has separate storage.

  Checked claims:
  * The original second interpreter supplies the script, reader and executable images.
  * An external frame transports the same source to later states.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- All external reads match a locking interpreter with the null slot and
key. The original scriptSig and flag word remain explicit witnesses. -/
def NullSource (hash : List UInt8) (m : Memory) (deep : Bool := false) : Prop :=
  ∃ sig flags key s, NullLock flags key (118 :: 169 :: 20 :: (hash ++ [136, 172]))
    (Split.memory sig (Script.payToPubKeyHashScript hash)) s ∧
    ∀ a n, ExternalAt deep a n → readLE m a n = readLE s.mem a n

/-- Preserving external reads keeps the same locking interpreter. -/
theorem NullSource.after {deep : Bool} (source : NullSource hash m deep)
    (keep : ∀ a n, External a n → readLE heap a n = readLE m a n) :
    NullSource hash heap deep := by
  obtain ⟨sig, flags, key, s, lock, before⟩ := source
  exact ⟨sig, flags, key, s, lock, fun a n gap =>
    (keep a n gap.outer).trans (before a n gap)⟩

/-- The selected script, original end pointer and checked link resources
support reading the given suffix from the current state. -/
theorem NullSource.inputs {off : Nat} (source : NullSource hash m) (size : hash.length = 20)
    (fit : off + n ≤ 25) (active : off < 25) :
    Core.EndAt m (registers 6) (data + 25) ∧
    Eval.Reader permissions m coreAMD64EvalScriptBase sp 0x6000 (data + word off) n ∧
    ∃ r, Eval.Payload.Inputs permissions live m r coreAMD64EvalScriptBase sp low 0x6000
      (registers 9) 0xc0ffee (data + word off) n := by
  obtain ⟨sig, flags, key, s, lock, keep⟩ := source
  have object : External (registers 6) 32 :=
    ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide),
      fun _ => separate (by decide) (by decide) (by decide)⟩,
      separate (by decide) (by decide) (by decide)⟩
  have key := keep _ _ externalGuard
  have layout := lock.program.storage
  have env := lock.inputs
  have rd := lock.program.reader
  simp only [List.length_cons, List.length_append, size, List.length_nil] at layout rd env
  rw [lock.call.2.2.2.2.2.2.1] at layout
  refine ⟨⟨data, 25, ?_, by decide, rfl⟩,
    ⟨externalCode keep rd.code rd.exec env.reader, rd.exec, rd.safe,
      ⟨rd.script.1.field off n fit, rd.script.2.1.field off n fit,
        rd.script.2.2.field off n fit⟩,
      env.readable.field off 1 active, rd.read, rd.write, rd.key⟩,
    s.regs, env.forNext (externalCode keep) key fit⟩
  have same : readLE m (registers 6) 8 = readLE s.mem (registers 6) 8 :=
    keep _ _ ⟨object.1.field 0 8 (by decide), object.2.field 0 8 (by decide)⟩
  have len := keep _ _ ⟨object.1.field 28 4 (by decide), object.2.field 28 4 (by decide)⟩
  unfold Core.Storage
  erw [same, len]
  exact layout

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
