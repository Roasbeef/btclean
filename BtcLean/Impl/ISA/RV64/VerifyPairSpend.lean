import BtcLean.Impl.ISA.RV64.VerifyPairReturn

/-!
  # The linked RV64 verifier on two nonempty pushes

  The locking script begins with any complete push of 1 to 520
  bytes. The second push can have a different encoding and length.
  The verifier must use the second payload, even when the first
  value has the opposite truth value.

  Checked claims:
  * Both interpreter calls, the truth scan and the final three
    releases end in a checked return to the original caller.
  * The verdict agrees with scriptCheck on the selected input.
  * The status distinguishes a false top from an unexpected witness.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp low guard canary fn move data stop : Word}
  {live remaining : Word → Prop} {response : State → Option State}
  {op next : UInt8} {tail rest : List UInt8} {token item : Script.Token}

/-- Heap responses are required only after the linked calls that
reach them. The final three releases follow the reader release and
the checked path to the verifier's main stack destructor. -/
def PairResources (p : Permissions) (live remaining : Word → Prop) (fn move : Word)
    (response : State → Option State) (bias sp guard data stop : Word) (r : Nat → Word)
    (m : Memory) (token item : Script.Token) : Prop :=
  let eval := bias + coreRV64EvalScriptBase
  let base := bias + coreRV64VerifyScriptBase
  let n := token.data.length
  let k := item.data.length
  ∀ s, Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
      ⟨base, r, m⟩ s → EvalCall base sp guard r 328 (r 11) 344 s →
    PairHeap p live response eval move sp data stop token item s ∧
    ∀ ptr dest array addr v back start,
      Eval.Payload.ReachedPair p live response eval move (child sp) ptr dest array addr n k s v →
      Eval.Payload.ViaDelete p (Eval.Payload.retainedPair live (child sp) ptr array addr n k)
        response eval (child sp) dest (max n k) v back →
      CheckedTrace p back start → start.pc = base + 380 →
      PairReleases p remaining response base sp array ptr addr n k start

/-- For an empty scriptSig and two complete nonempty locking pushes
the pinned RV64 verifier returns scriptCheck. Its top item determines
truth before the unexpected-witness rule can reject a true value. -/
theorem returns_pair {flags : BtcLean.Script.Flags} {coins : List Coin} {tx : Tx}
    {input : TxIn} {coin : Coin} {i : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (parse : Script.Token.read op tail = some (token, next :: rest))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (readNext : Script.Token.read next rest = some (item, []))
    (positive : 0 < item.data.length) (limit : item.data.length ≤ 520)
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
    (lib : PushLibrary p live response bias move sp (r 15) m token.data.length)
    (tables : PairTables p live m bias sp (r 15))
    (library : PairLibrary p live bias move sp (r 15) m item.data.length)
    (heap : PairResources p live remaining fn move response bias sp guard data stop
      r m token item) :
    let ok := BtcLean.Script.scriptCheck flags coins i tx
    ∃ s t u ptr dest array addr,
      Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      PairPushed p live response (bias + coreRV64EvalScriptBase) move sp ptr dest array addr
        token.data item.data s t ∧
      CheckedTrace p t u ∧
      ThroughPair p remaining response (bias + coreRV64VerifyScriptBase) sp array ptr addr
        token.data.length item.data.length u
        (Returned r remaining m sp low ok (pushStatus (Script.castToBool item.data) ok)) := by
  have seq := Spend.PushSequence.cons parse pos bound
    (Spend.PushSequence.cons readNext positive limit Spend.PushSequence.nil)
  have small := pairLength parse bound readNext limit
  rw [Spend.scriptCheck_pushSequence flags ordered selected spent sig pk seq small (by simp)]
  obtain ⟨s, path, call, witness, bit, intact⟩ :=
    reachPk loaded frames env runtime ready stack off unlock
  have input := locking.pair object script reach apart readable seq
  have resume :=
    suffix.continuationFor loaded frames env locking input stack link witness bit intact
  obtain ⟨requests, release⟩ := heap s path call
  obtain ⟨ptr, dest, array, addr, t, u, run, scan, choice⟩ :=
    pairTest loaded frames env minimal locking space reach readable object script text maximum
      copy tables lib library parse pos bound readNext positive limit call intact requests resume
  refine ⟨s, t, u, ptr, dest, array, addr, path, run, scan,
    run.finish resume call space copy.copy.write intact.1 choice ?_⟩
  intro start trace pc
  obtain ⟨v, back, before, pair, via, tail, _, step⟩ := run.1
  exact release ptr dest array addr v back start pair via
    ((tail.tail step).trans (scan.trans trace)) pc

end BtcLean.Impl.ISA.RV64.Verify
