import BtcLean.Impl.ISA.X86.EngineWitnessSigLeave

/-!
  # CHECKSIG leaves the final locking-script position intact

  Checked claims:
  * The original engine and cursor survive both Boolean publications.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.RV64.EngineWitness (low)
variable {o j l z result out dest : State} {link : Word} {bytes : List UInt8}


open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)
variable {h : List UInt8} {last : State}

/-- The same constructor return, fixed engine fields and reset separator
can be tracked for any incoming register file. -/
def SigConstructor (m : Memory) (init : Nat → Word) (sig : List UInt8) (heap : Memory) : Prop :=
  ∃ s, Returned permissions live respond old 0 (window 0) (window 1) (window 2) (window 3)
      init .unknown m 0xc000 (word sig.length) (word sig.length) s ∧
    LockFields (window 0) (window 1) s.mem heap ∧ readLE heap (window 0 + 168) 8 = 0

/-- The control fields of the selected script are independent of the
Boolean written to the main stack. -/
structure SigControls (m : Memory) (i : Nat) (sig h : List UInt8) (last : State)
    (init : Nat → Word := Split.regs i (Script.payToPubKeyHashScript h)) : Prop where
  /-- The remaining input and engine controls still come from this constructor. -/
  fixed : SigConstructor m init sig last.mem
  /-- The public-key hash script is selected with an empty alternate stack. -/
  context : PushContext last.mem (window 0) 1
  /-- The tokenizer has advanced through byte 25 without error. -/
  endAt : readLE last.mem (window 0 + 248) 8 = 0 ∧
    readLE last.mem (window 0 + 204) 4 = 25 ∧ readLE last.mem (window 0 + 184) 8 = 25
  /-- The zero-based opcode index and operation charge are both four. -/
  count : readLE last.mem (window 0 + 160) 8 = 4 ∧ readLE last.mem (window 0 + 376) 8 = 4

/-- The handler's protected caller reads retain the original engine
and all control fields at the last opcode, up to the new stack depth. -/
theorem EqualKept.controlsWith {init : Nat → Word} (held : EqualKept s.mem last.mem)
    (call : CheckSigCall m sig h signature key z s) (size : h.length = 20)
    (fixed : SigConstructor m init sig s.mem) :
    SigControls m i sig h last init := by
  obtain ⟨_, before, _, _, charged, _, entry⟩ := call.1
  have field := held.engine entry.engine
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨start, ret, same, reset⟩ := fixed
    have keep : ∀ a n, FixedRead a n → readLE last.mem a n = readLE s.mem a n := by
      intro a n read
      refine held a n (read.held (priorSpan (by decide)) (priorSpan (by decide)))
        (read.apart ?_ ?_) read.dup.2.2.2.2.2.1
      all_goals exact separate (by decide) (by decide) (by decide)
    exact ⟨start, ret, fun a n r => (keep a n (.inl r)).trans (same a n r),
      (keep _ _ (.inr ⟨rfl, rfl⟩)).trans reset⟩
  · simpa (disch := decide) only [PushContext, field] using charged.context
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

/-- With clear flags the caller retains the same final engine fields. -/
theorem EqualKept.controls (held : EqualKept s.mem last.mem)
    (call : CheckSigCall m sig h signature key z s) (size : h.length = 20)
    (fixed : FromConstructor m i sig h s.mem) :
    SigControls m i sig h last :=
  held.controlsWith (i := i) (init := Split.regs i (Script.payToPubKeyHashScript h))
    call size fixed

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
