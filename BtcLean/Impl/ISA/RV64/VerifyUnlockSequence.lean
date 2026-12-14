import BtcLean.Impl.ISA.RV64.VerifySplitEntry
import BtcLean.Impl.ISA.RV64.VerifySequenceSpend

/-!
  # RV64 scriptSig execution through the locking call

  A nonempty sequence of pushes fills the main stack before
  VerifyScript selects the locking program. With P2SH disabled
  the verifier keeps the original array and prepares a second
  execution record.

  Checked claims:
  * The checked unlocking interpreter returns through its own
    link with exactly the payloads in script order.
  * The verifier reaches the second interpreter with all occupied
    slots and bytes intact, including false stack items.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {live : Word → Prop}
  {base sp guard canary verdict array slot ptr : Word} {capacity : Nat}
  {response : State → Option State} {s t : State} {rest : Items} {bytes : List UInt8}

variable {m heap : Memory} {remaining : Word → Prop} {items : Items}
  {low code : Word} {regs : Nat → Word}

variable {bias fn move data stop witness : Word} {op : UInt8} {tail : List UInt8}
  {enabled empty p2sh : Bool} {u : State} {tokens : List Script.Token}

/-- With the P2SH copy disabled, a nonempty sequence of up to
1,000 pushes reaches the second interpreter call with the stack
from independent scriptSig evaluation. -/
theorem reachUnlockSequence {input : TxIn}
    (sig : input.scriptSig.code.val = op :: tail)
    (seq : Spend.PushSequence (op :: tail) tokens)
    (small : (op :: tail).length ≤ 10000) (limit : tokens.length ≤ 1000)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720)
    (off : r 13 &&& 32 = 0) (minimal : r 13 &&& 64 = 0)
    (unlock : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 10) data stop input.scriptSig.code.val)
    (space : child sp = low + 144)
    (object : Span live (r 10) 32) (apart : DisjointRead low 144 (r 10) 32)
    (readable : Span p.readable data (op :: tail).length)
    (script : Span live data (op :: tail).length)
    (text : Span live (bias + coreRV64EvalScriptBase + 0xa50a) TokenizerImages.coreRV64GetOp.size)
    (maximum : Span live (bias + coreRV64VectorMaxBase) coreRV64VectorMax.size)
    (copy : Zero p live remaining m bias sp guard canary r)
    (tables : PairTables p live m bias sp (r 15))
    (library : ∀ token ∈ tokens, PairLibrary p live bias move sp (r 15) m token.data.length)
    (body : Protected live sp low (r 15) (bias + coreRV64VerifyScriptBase) part.size)
    (stub : Protected live sp low (r 15) (bias + coreRV64MemsetPLTBase) coreRV64MemsetPLT.size)
    (slot : Protected live sp low (r 15) (bias + coreRV64MemsetSlot) 8)
    (noCopy : r 13 &&& 1 = 0)
    (heap : ∀ s, Memset.Via p fn response [sp + 217, sp + 258]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s →
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 224 (r 10) 216 s →
      Eval.Payload.Sequence.Runtime p live response bias move (child sp) s tokens) :
    ∃ s t u array capacity items,
      Memset.Via p fn response [sp + 217, sp + 258]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 224 (r 10) 216 s ∧
      SequencePushed p live response bias move sp array capacity items tokens s t ∧
      (∀ flags checker, Script.eval flags .base checker 0 input.scriptSig.code.val [] =
        .ok (items.map Prod.snd).reverse) ∧
      Memset.Via p fn response [sp + 345, sp + 386] t u ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 u ∧
      u.regs 18 = selectedWitness (bias + coreRV64VerifyScriptBase) (r 12) ∧
      readLE u.mem (sp + 8) 8 = 0 ∧
      EmptyCopy u.mem sp ∧ Saved u.mem sp canary r ∧
      MainStack p live u.mem sp array capacity items ∧
      ∀ a k, Protected live sp low (r 15) a k → readLE u.mem a k = readLE m a k := by
  rw [sig] at unlock
  obtain ⟨s, path, call, chosen, intact⟩ :=
    reachSigWithWitness loaded frames env runtime ready stack off
  have fields : Fields sp (r 15) s.regs :=
    ⟨.inl call.2.2.2.2.2.2.2.1, call.2.2.2.2.2.2.2.2.1⟩
  have setup := setupSequenceAt loaded frames env minimal unlock space apart readable
    object script text maximum copy tables library seq small call (by decide) fields intact
  have target := call.1
  rw [eval_location] at target
  have entry : (⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  obtain ⟨array, capacity, items, back, run, order, before, t, trace, ret, step, post⟩ :=
    Eval.Payload.returns_sequence setup seq limit (response := response)
      (by rw [entry]; exact heap s path call)
  rw [entry] at run
  have view := sequenceStackAt seq order call.2.2.1 post
  have frame := copy.frame.1.mono copy.subset
  have effects : Eval.Numeric.Effects live s.regs low (child sp) s.mem t.mem := by
    intro a n span gap
    apply post.2.2.2.2.2.2 a n span
    rw [Eval.Numeric.readerBase space]
    exact gap.storeField 32 112 (by decide)
  obtain ⟨pc, yes, vector, witness, regs, empty, saved, keep⟩ :=
    unlockFrame (t := t) env frame space call chosen intact post.1 post.2.1 post.2.2.1 effects
  obtain ⟨u, passed, next, selected, bit, writes⟩ :=
    passStack ((loaded.context frames).protectedReads body stub slot keep) runtime
      pc yes vector regs saved noCopy
  have stored := view.written writes frame copy.reserved.frame
    (fun nz => (copy.reserved.status nz).1)
  refine ⟨s, t, u, array, capacity, items, path, call,
    ⟨⟨back, before, run, trace, ret, step⟩, order, post⟩, ?_, passed, next,
    selected.trans witness, bit.trans noCopy, ?_, writes.2.2, stored,
    fun a n safe => (writes.1 a n safe.2.2).trans (keep a n safe)⟩
  · intro flags checker
    rw [sig, order]
    exact Spend.eval_pushSequence flags checker seq small limit
  have words := writes.2.1
  unfold Keeps at words
  simpa (disch := decide) only [EmptyCopy, words] using empty

end BtcLean.Impl.ISA.RV64.Verify
