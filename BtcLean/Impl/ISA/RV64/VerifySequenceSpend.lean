import BtcLean.Impl.ISA.RV64.VerifySequencePushed
import BtcLean.Impl.ISA.RV64.EvalPayloadSequence

/-!
  # The linked RV64 verifier on a sequence of nonempty pushes

  Start at the original verifier entry and run both interpreters.
  The sequence supplies the expected payloads. The linked code
  constructs the stack and tests its last occupied slot.

  Checked claims:
  * The verifier returns scriptCheck for a nonempty push sequence
    within the size, payload and stack limits.
  * The returned status distinguishes a false top from an
    unexpected witness.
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

/-- Given an empty unlocking script and a complete sequence of
nonempty locking pushes, the RV64 verifier returns scriptCheck
after releasing every item and its enclosing allocation. -/
theorem returns_sequence {flags : BtcLean.Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (seq : Spend.PushSequence (op :: tail) tokens)
    (small : (op :: tail).length ≤ 10000) (limit : tokens.length ≤ 1000)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (off : r 13 &&& 32 = 0) (minimal : r 13 &&& 64 = 0)
    (unlock : EmptyScript p m sp (r 15) (r 10))
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 11) data stop (op :: tail))
    (space : child sp = low + 144) (reach : DisjointRead low 144 (r 11) 32)
    (apart : DisjointRead low 144 data (op :: tail).length)
    (readable : Span p.readable data (op :: tail).length)
    (object : Span live (r 11) 32) (script : Span live data (op :: tail).length)
    (text : Span live (bias + coreRV64EvalScriptBase + 0xa50a) TokenizerImages.coreRV64GetOp.size)
    (maximum : Span live (bias + coreRV64VectorMaxBase) coreRV64VectorMax.size)
    (copy : Zero p live remaining m bias sp guard canary r)
    (suffix : Suffix p live remaining m bias sp low guard r flags (tx.inputWitness i))
    (tables : PairTables p live m bias sp (r 15))
    (library : ∀ token ∈ tokens, PairLibrary p live bias move sp (r 15) m token.data.length)
    (heap : SequenceResources p live remaining fn move response bias sp guard r m tokens) :
    let ok := BtcLean.Script.scriptCheck flags coins i tx
    ∃ s t u array capacity items,
      Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      SequencePushed p live response bias move sp array capacity items tokens s t ∧
      CheckedTrace p t u ∧
      ThroughStack p remaining response (bias + coreRV64VerifyScriptBase) sp array capacity items u
        (Returned r remaining m sp low ok (pushStatus (Spend.pushTruth tokens) ok)) := by
  rw [Spend.scriptCheck_pushSequence flags ordered selected spent sig pk seq small limit]
  obtain ⟨s, path, call, witness, bit, intact⟩ :=
    reachPk loaded frames env runtime ready stack off unlock
  have input := locking.pair object script reach apart readable seq
  have resume :=
    suffix.continuationFor loaded frames env locking input stack link witness bit intact
  obtain ⟨requests, release⟩ := heap s path call
  have setup := setupSequence loaded frames env minimal locking space reach readable object
    script text maximum copy tables library seq small call intact
  have target := call.1
  rw [eval_location] at target
  have entry : (⟨bias + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  have result := Eval.Payload.returns_sequence setup seq limit
    (response := response) (by rw [entry]; exact requests)
  obtain ⟨array, capacity, items, back, run, order, before, t, tail, ret, step, post⟩ := result
  rw [entry] at run
  refine ⟨s, t, ?_⟩
  have done := finishSequence (response := response) seq order call space intact.1 resume post
    (fun image ex span => CheckedTrace.mapped (tail.tail step)
      (run.mapped image ex span (Eval.writableApart copy.copy.write ex.2)) ex.2)
    (fun start trace pc => release array capacity items back start run order
      ((tail.tail step).trans trace) pc)
  obtain ⟨u, scan, out⟩ := done
  exact ⟨u, array, capacity, items, path, ⟨⟨back, before, run, tail, ret, step⟩, order, post⟩,
    scan, out⟩

end BtcLean.Impl.ISA.RV64.Verify
