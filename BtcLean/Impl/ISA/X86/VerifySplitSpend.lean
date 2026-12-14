import BtcLean.Impl.ISA.X86.VerifySplitRuntime
import BtcLean.Impl.ISA.Spend.SplitPush

/-!
  # The checked x86-64 spend with a push in each script

  VerifyScript calls the interpreter twice on the same stack.
  The unlocking item survives the second read and growth. With
  all verification flags clear only the locking item determines
  the verdict. Both scripts may use any supported push encoding.

  Checked claims:
  * The linked verifier checks the selected scriptSig followed by
    the spent scriptPubKey under the given ABI and service contracts.
  * The interpreter returns at +324 and +523 and the outer RET
    agrees with scriptCheck after the final releases.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary move fresh ptr buf data stop : Word}
  {live remaining : Word → Prop} {response : State → Option State} {s t u : State}
  {op : UInt8} {tail bytes : List UInt8} {token : Script.Token}

/-- The verifier returns the independent result for an input with
one nonempty push in each script. With flags clear the status is
success or EVAL_FALSE according to the second payload. -/
theorem returns_splitPush {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin} {i : Nat}
    {first : UInt8} {rest : List UInt8} {left : Script.Token} {src endSig ret : Word}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = first :: rest)
    (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (unlock : Script.Token.read first rest = some (left, []))
    (nonempty : 0 < left.data.length) (limit : left.data.length ≤ 520)
    (lock : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (ctx : Context p m bias sp fs (r 9) canary)
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632)
    (link : Link p m sp (r 9) ret) (off : r 1 = 0)
    (unlocking : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 7)
      src endSig (first :: rest))
    (sigSpan : Span live src (first :: rest).length)
    (sigGap : DisjointRead low 136 src (first :: rest).length)
    (sigRead : UserSpan p.readable src (first :: rest).length)
    (locking : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6)
      data stop (op :: tail))
    (obj : Span live (r 6) 32) (objGap : DisjointRead low 136 (r 6) 32)
    (span : Span live data (op :: tail).length)
    (gap : DisjointRead low 136 data (op :: tail).length)
    (read : UserSpan p.readable data (op :: tail).length)
    (reader : Span live (bias + coreAMD64EvalScriptBase + 0xd3b0)
      TokenizerImages.coreAMD64GetOp.size)
    (res : Zero p live remaining m bias sp low fs canary r)
    (guards : SavedGuards live bias low) (scratch : Span live low 136)
    (text : TemplateText p m sp (bias + coreAMD64VerifyScriptBase) verdictCode)
    (image : Span live (bias + coreAMD64VerifyScriptBase) verdictCode.size)
    (lib : PushLibrary p live response bias move sp low (r 9) m left.data.length)
    (heap : UnlockPushHeap p live response bias move sp low fs r f m left.data.length)
    (runtime : SplitRuntime p live remaining response bias move sp low fs canary data stop
      r f m left.data token) :
    let ok := Script.scriptCheck .none coins i tx
    ∃ fresh ptr s array address t u,
      SplitPath p live response bias move sp low fs canary r f m fresh ptr left.data s ∧
      SplitPushed p live response bias move sp low fs (r 9) fresh ptr array address
        left.data token.data s t ∧
      CheckedTrace p t u ∧
      ThroughStack p remaining response (bias + coreAMD64VerifyScriptBase) sp array 2
        [(ptr, left.data), (address, token.data)] u
        (Returned r remaining m sp low fs ret ok
          (pushStatus (Script.castToBool token.data) ok)) := by
  have result := Spend.scriptCheck_splitPush .none ordered selected spent sig pk
    (.cons unlock nonempty limit .nil) (.cons lock pos bound .nil)
    (Spend.payloadLength unlock limit) (Spend.payloadLength lock bound)
  rw [result]
  simp only [Script.Flags.none, Bool.false_and, Bool.not_false, Bool.and_true]
  obtain ⟨fresh, ptr, s, path, start⟩ :=
    reachSplitPush unlock nonempty limit ctx warm stack link off unlocking sigSpan sigGap sigRead
      locking obj objGap span gap read reader res guards lib heap
  obtain ⟨array, address, t, u, done, trace, ret⟩ :=
    runtime.returned path start nonempty lock pos bound stack off res scratch text image
  exact ⟨fresh, ptr, s, array, address, t, u, path, done, trace, ret⟩

end BtcLean.Impl.ISA.X86.Verify
