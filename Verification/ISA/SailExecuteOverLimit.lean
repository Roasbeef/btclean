import SailExecuteDepthReturn
import SailExecuteConstructor

/-!
  # RV64 btcd Execute rejects at the first excess depth in Sail

  Use the same selected transaction input and spent output as the
  independent Script specification. The linked entry has CLEANSTACK,
  SIGPUSHONLY, MINIMALDATA and WITNESS disabled. The pure stack error
  arises before any witness or final Boolean check.

  Checked claims:
  * The paired constructor returns the engine used for all 1,001
    pushes. Its four allocations and the error copy are explicit
    runtime responses.
  * The paired push loop, stack check and linked returns report
    the stack-size error and the same false verdict as scriptCheck.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

open NewEngine (Setup StackSetup ParserImage ParseInput ObjectRuntime StackRuntime
  ViaObject ObjectCall ViaPair StackCall ViaStack ViaStacks Objects StackAllocations
  Returned Clear StackClear Transaction child child_top)
open Execute (Images DispatchStack invoke PushAfter PushItems PushControl)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair main alt script cap ra data a g len capacity : Word}
  {respond : State → Option State} {s t : State} {code : Array (BitVec 8)}
  {bytes : List UInt8} {tokens : List Script.Token} {n i : Nat}

open BtcLean.Script in
/-- The selected input fails at the first excess push. Every client
instruction in NewEngine and Execute through the rejection return
agrees with Sail. The actual error interface reports code 16 with
the linked description pointer and length. -/
theorem paired_executePushOverLimit (ramOK : UserRAM p) (flags : BtcLean.Script.Flags)
    {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : Spend.PushSequence bytes tokens) (size : bytes.length ≤ 10000)
    (depth : tokens.length = 1001)
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i tx.body.inputs.val.length 0)
    (entry : Execute.PushOverLimitEntry p live respond m r old ra e bytes) :
    scriptCheck flags coins i tx = false ∧
    ∃ vm pair main alt s t protect u,
      PairedConstructor p live respond old vm pair main alt m r s ∧
      Returned p live respond old vm pair main alt r m e.script 0 e.cap s ∧
      PairedExcess p live m r old vm main ra bytes tokens s t ∧
      Execute.DepthLive live protect old vm ∧
      PairedConversion p DepthText protect respond (btcdRV64EngineStepBase + 1284)
        16 0x5a8a0e 38 t u ∧
      PairedReturnIn p DepthText u (Execute.DepthRejected live m old vm main ra (r 27)
        bytes.length (scriptCheck flags coins i tx)) := by
  obtain ⟨env, clean, pushOnly, minimal, witness, stack, runtime, apart, free, image, first,
    second, length, support, allocations, src, even, images, code, dispatch, table, box, link,
    calls⟩ := entry
  have nonempty : 0 < bytes.length := List.length_pos_of_ne_nil fun h => by
    rw [seq.nil_iff.mp h] at depth
    contradiction
  obtain ⟨vm, pair, main, alt, s, start⟩ := execute_start seq size nonempty e env clean
    pushOnly minimal witness stack runtime apart free image first second length support
    allocations src even images code dispatch table (by
      intro vm pair main alt s ret
      obtain ⟨frame, array, _⟩ := calls vm pair main alt s ret
      exact ⟨frame, array⟩)
  have ret := execute_returned start.ret
  obtain ⟨t, path⟩ := start.pairedLimit ramOK seq size depth ra
  obtain ⟨_, _, protect, regions, convert⟩ := calls vm pair main alt s ret
  obtain ⟨u, copy, rejected⟩ := path.reject ramOK ret env images image second support code
    dispatch free apart box regions convert link
  rw [Spend.scriptCheck_pushSequenceOverLimit flags ordered selected spent sig pk seq size depth]
  exact ⟨rfl, vm, pair, main, alt, s, t, protect, u,
    start.constructor ramOK support, ret, path, regions, copy, rejected⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_executePushOverLimit

end BtcLean.Impl.ISA.RV64.SailCheck
