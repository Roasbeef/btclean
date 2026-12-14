import BtcLean.Impl.ISA.RV64.VerifySplitResources

/-!
  # RV64 VerifyScript on two nonempty base scripts

  The transaction input supplies the unlocking bytes. Its spent
  coin supplies the locking bytes. The two executions share the
  main stack and use different interpreter records.

  Checked claims:
  * With flags clear and one data push per script, the linked
    verifier returns the independent per-input Script verdict.
  * The trace covers both interpreter returns and stack destruction.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {s t u : State}
  {bias base move sp low guard canary fn data stop fresh ptr buf array addr : Word}
  {live remaining : Word → Prop} {response : State → Option State} {n : Nat}
  {op : UInt8} {token : Script.Token} {tail bytes : List UInt8}

/-- On the selected input with one legal nonempty data push in
each script and no flags, the original verifier returns scriptCheck
and preserves the caller through destruction of both items. -/
theorem returns_splitPush {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin} {i : Nat}
    {first : UInt8} {rest : List UInt8} {left : Script.Token} {src endSig : Word}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = first :: rest)
    (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (unlock : Script.Token.read first rest = some (left, []))
    (nonempty : 0 < left.data.length) (limit : left.data.length ≤ 520)
    (lock : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (link : r 1 &&& ~~~1 = r 1)
    (off : r 13 &&& 32 = 0) (minimal : r 13 &&& 64 = 0)
    (plain : r 13 &&& 1 = 0)
    (unlocking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 10) src endSig input.scriptSig.code.val)
    (sigRead : Span p.readable src (first :: rest).length)
    (sigSpan : Span live src (first :: rest).length)
    (locking : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 11) data stop (op :: tail))
    (space : child sp = low + 144) (reach : DisjointRead low 144 (r 11) 32)
    (apart : DisjointRead low 144 data (op :: tail).length)
    (readable : Span p.readable data (op :: tail).length)
    (object : Span live (r 11) 32) (script : Span live data (op :: tail).length)
    (text : Span live (bias + coreRV64EvalScriptBase + 0xa50a) TokenizerImages.coreRV64GetOp.size)
    (maximum : Span live (bias + coreRV64VectorMaxBase) coreRV64VectorMax.size)
    (copy : Zero p live remaining m bias sp guard canary r)
    (suffix : Suffix p live remaining m bias sp low guard r .none (tx.inputWitness i))
    (tables : PairTables p live m bias sp (r 15))
    (legacy : Legacy p live remaining m bias sp low guard r)
    (gaps : SplitGaps p bias low)
    (lib : PushLibrary p live response bias move sp (r 15) m left.data.length)
    (library : PairLibrary p live bias move sp (r 15) m token.data.length)
    (heap : SplitResources p live remaining fn move response bias sp guard r m
      left.data token.data) :
    SplitRun p live remaining fn move response bias sp low guard r m left.data token.data
      (Script.scriptCheck .none coins i tx) := by
  have result := Spend.scriptCheck_splitPush .none ordered selected spent sig pk
    (.cons unlock nonempty limit .nil) (.cons lock pos bound .nil)
    (Spend.payloadLength unlock limit) (Spend.payloadLength lock bound)
  rw [result]
  simp only [Script.Flags.none, Bool.false_and, Bool.not_false, Bool.and_true]
  obtain ⟨body, stub⟩ := legacy.prefix (loaded.context frames) gaps.write
  obtain ⟨s, t, u, buf, fresh, ptr, pre, start, push, _, path, call, witness, bit, backup,
      saved, header, item, keep⟩ :=
    reachSplitPush sig unlock nonempty limit loaded frames env runtime ready stack off minimal
      unlocking space sigRead sigSpan text maximum copy lib body stub legacy.slot plain heap.unlock
  obtain ⟨ctx, resume⟩ := gaps.resume loaded frames env stack link minimal plain locking reach
    apart readable object script text maximum copy suffix legacy tables library lock pos bound
    call witness bit backup saved keep
  have prior := push.inherited call (copy.frame.1.mono copy.subset) nonempty header item
  obtain ⟨array, addr, v, pass⟩ :=
    lockingPush ctx prior call lock pos bound (heap.lock s t u buf fresh ptr push path call)
  obtain ⟨w, trace, done⟩ := pass.finish unlock nonempty limit lock pos bound call space keep
    resume copy.copy.write (heap.release u v fresh ptr array addr · pass)
  exact ⟨s, t, u, v, w, buf, fresh, ptr, array, addr, pre, start, push, path,
    call, header, item, pass, trace, done⟩

end BtcLean.Impl.ISA.RV64.Verify
