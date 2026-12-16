import BtcLean.Impl.ISA.X86.VerifyUnlockReadDepth

/-!
  # The x86-64 reader at the selected commitment

  A single locking interpreter supplies the script object, code
  and allocation sites at every cursor. Only the readable data
  range changes when a token advances.

  Checked claims:
  * A retained locking entry supplies the reader at any live suffix.
  * The next length byte reads the complete 20-byte commitment.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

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

/-- External fields and images still come from this locking interpreter. -/
def Source (hash : List UInt8) (m : Memory) (deep : Bool := false) : Prop :=
  ∃ sig signature key ptr address old s, LockStack permissions live 0 sp low 0x6000 0xc0ffee
    data (data + 25) registers (Split.memory sig (Script.payToPubKeyHashScript hash))
    (118 :: 169 :: 20 :: (hash ++ [136, 172])) old 2 [(ptr, signature), (address, key)] s ∧
    ∀ a n, ExternalAt deep a n → readLE m a n = readLE s.mem a n

/-- Preserving the external fields keeps the source of the next read. -/
theorem Source.after {deep : Bool} (source : Source hash m deep)
    (keep : ∀ a n, External a n → readLE heap a n = readLE m a n) :
    Source hash heap deep := by
  obtain ⟨sig, signature, key, ptr, address, old, s, lock, before⟩ := source
  exact ⟨sig, signature, key, ptr, address, old, s, lock, fun a n gap =>
    (keep a n gap.outer).trans (before a n gap)⟩

omit supplied in
/-- Preserving external reads keeps every live executable image. -/
theorem externalCode (keep : ∀ a n, External a n → readLE heap a n = readLE m a n)
    {code : Array (BitVec 8)} (image : Mapped a code m)
    (ex : UserSpan permissions.executable a code.size) (liveAt : Span live a code.size) :
    Mapped a code heap := by
  intro i hi
  have eq := keep _ _ (External.text (ex.field i 1 hi) (liveAt.field i 1 hi))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  apply Eq.trans _ (image i hi)
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

omit supplied in
/-- The saved guard lies outside the frames and all four scratch regions. -/
theorem externalGuard : External (0x6000 + 40) 8 :=
  ⟨⟨held (by decide), separate (by decide) (by decide) (by decide),
    separate (by decide) (by decide) (by decide),
    fun _ => separate (by decide) (by decide) (by decide)⟩,
    separate (by decide) (by decide) (by decide)⟩

/-- The selected script, original end pointer and checked link resources
support reading the given suffix from the current state. -/
theorem Source.inputs {off : Nat} (source : Source hash m) (size : hash.length = 20)
    (fit : off + n ≤ 25) (active : off < 25) :
    Core.EndAt m (registers 6) (data + 25) ∧
    Eval.Reader permissions m coreAMD64EvalScriptBase sp 0x6000 (data + word off) n ∧
    ∃ r, Eval.Payload.Inputs permissions live m r coreAMD64EvalScriptBase sp low 0x6000
      (registers 9) 0xc0ffee (data + word off) n := by
  obtain ⟨sig, signature, key, ptr, address, old, s, lock, keep⟩ := source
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

omit supplied in
/-- The direct push consumes the commitment and leaves exactly
OP_EQUALVERIFY and OP_CHECKSIG. -/
theorem literalRead (size : hash.length = 20) :
    Script.Token.read 20 (hash ++ [136, 172]) = some (⟨20, hash⟩, [136, 172]) := by
  have read := Script.Token.read_pushEncoding (data := hash) (by omega) [136, 172]
  rw [size] at read
  exact read

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
