import BtcLean.Impl.ISA.X86.EngineWitnessSigLeave

/-!
  # The x86-64 Step test after CHECKSIG parse failure

  Checked claims:
  * The charged last opcode leaves a single nil slice in the
    original main array.
  * Both enclosing helpers restore Step with its selected script,
    cursor, opcode index and operation count still available.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)


variable {f last : State}


/-- The opcode consumed the locking script's last byte and left
one false item. Step has yet to test the depth and advance the index. -/
structure SigStep (m : Memory) (i : Nat) (sig h : List UInt8) (s e f last : State) : Prop where
  /-- The original caller survived both service replies. -/
  origin : SigOrigin s e
  /-- CHECKSIG stored its result and returned through its own link. -/
  stored : SigStored s e f
  /-- Both enclosing epilogues restored Step. -/
  leave : EqualReturns f last
  /-- The original caller and program remain protected. -/
  kept : Core.Heap.Preserved live old 296 m last.mem
  /-- The remaining input and engine controls still come from this constructor. -/
  fixed : FromConstructor m i sig h last.mem
  /-- The public-key hash script is selected with an empty alternate stack. -/
  context : PushContext last.mem (window 0) 1
  /-- One stack item remains, a nil slice. -/
  stack : SliceAt last.mem (window 0 + 288) (window 2) 1 1003 ∧
    SliceAt last.mem (window 2) 0 0 0
  /-- The tokenizer has advanced through byte 25 without error. -/
  endAt : readLE last.mem (window 0 + 248) 8 = 0 ∧
    readLE last.mem (window 0 + 204) 4 = 25 ∧ readLE last.mem (window 0 + 184) 8 = 25
  /-- The zero-based opcode index and operation charge are both four. -/
  count : readLE last.mem (window 0 + 160) 8 = 4 ∧ readLE last.mem (window 0 + 376) 8 = 4

/-- The restored caller reaches the depth test with a single false
operand, using the same receiver and constructor for all original fields. -/
theorem Skipped.step (skip : Skipped signature p e)
    (orig : SigOrigin s e) (call : CheckSigCall m sig h signature key z s)
    (size : h.length = 20) (code : CheckSigCode s.mem) (fixed : FromConstructor m i sig h s.mem)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    ∃ f last, SigStep m i sig h s e f last := by
  obtain ⟨_, before, _, _, charged, _, entry⟩ := call.1
  obtain ⟨t, placed⟩ := skip.store orig code ((DigestLayout.setupIn ok).after entry.kept)
  obtain ⟨f, stored⟩ := placed.leave skip orig code
  obtain ⟨last, leave⟩ := stored.leave orig call (DigestLayout.dispatchCodeIn ok)
  have held := stored.higher orig
  have field := held.engine entry.engine
  refine ⟨f, last, orig, stored, leave, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [leave.memory]
  · exact stored.kept orig call
  · apply fixed.after
    intro a n read
    refine held a n (read.held (priorSpan (by decide)) (priorSpan (by decide)))
      (read.apart ?_ ?_) read.dup.2.2.2.2.2.1
    all_goals exact separate (by decide) (by decide) (by decide)
  · simpa (disch := decide) only [PushContext, field] using charged.context
  · exact stored.fields orig
  · have input := charged.next
    have cursor := congrArg (BitVec.ofInt 32) input.view.cursor
    rw [BitVec.add_assoc, Btcd.RiscV.Tokenizer.signed32, BitVec.ofInt_toInt] at cursor
    change (readLE before.mem (window 0 + 204) 4).truncate 32 = 25 at cursor
    refine ⟨?_, ?_, ?_⟩ <;> rw [field _ _ (by decide) (by decide)]
    · simpa [BitVec.add_assoc] using input.clear
    · rw [← Next.readFour, cursor]
      rfl
    simpa [BitVec.add_assoc, word, keyHashLength size] using input.view.size
  exact ⟨(field _ _ (by decide) (by decide)).trans charged.position,
    (field _ _ (by decide) (by decide)).trans charged.charged⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
