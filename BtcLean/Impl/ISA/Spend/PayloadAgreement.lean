import BtcLean.Impl.ISA.RV64.VerifyPushSpend
import BtcLean.Impl.ISA.X86.VerifyPushSpend
import BtcLean.Impl.ISA.RV64.ExecutePayloadAbsent
import BtcLean.Impl.ISA.RV64.ExecutePayloadUnexpected
import BtcLean.Impl.ISA.X86.ExecutePayloadAbsent
import BtcLean.Impl.ISA.X86.ExecutePayloadUnexpected

/-!
  # Four linked verdicts for a single data push

  Each verifier receives the locking script of the selected coin
  and an empty unlocking script. The two Core returns expose the
  copied stack item and the final status. Both btcd machines use
  the selected input's script slice and their own runtime contracts.

  Checked claims:
  * All four checked runs agree with scriptCheck for a complete
    nonempty push of at most 520 bytes, including negative zero.
  * A nonempty unexpected witness produces a false verdict on all
    four targets even when Core reaches the false item first.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span DataAccess)
open BtcLean.Impl.ISA.X86 (UserSpan)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

namespace RV64.Verify

open BtcLean.Impl.Btcd.RiscV (State)
/-- The RV64 verifier receives the original script bytes and the
selected input's witness representation, with the allocator,
copy and release contracts at the linked call sites. -/
def PayloadEntry (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word)
    (bias sp low fn move : Word)
    (pk : List UInt8) (n : Nat) (flags : Script.Flags) (items : List (List UInt8)) : Prop :=
  ∃ guard canary data stop,
    Loaded p m bias sp (r 15) fn ∧
    Frames p sp ∧
    Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary ∧
    Memset.Runtime p fn response ∧
    WitnessReady p m bias sp ∧
    r 2 = sp + 720 ∧
    r 1 &&& ~~~1 = r 1 ∧
    r 13 &&& 32 = 0 ∧
    r 13 &&& 64 = 0 ∧
    EmptyScript p m sp (r 15) (r 10) ∧
    Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard
      (r 11) data stop pk ∧
    child sp = low + 144 ∧
    DisjointRead low 144 (r 11) 32 ∧
    DisjointRead low 144 data pk.length ∧
    Span p.readable data pk.length ∧
    Span live (r 11) 32 ∧
    Span live data pk.length ∧
    Span live (bias + coreRV64EvalScriptBase + 0xa50a) TokenizerImages.coreRV64GetOp.size ∧
    Span live (bias + coreRV64VectorMaxBase) coreRV64VectorMax.size ∧
    Zero p live remaining m bias sp guard canary r ∧
    Suffix p live remaining m bias sp low guard r flags items ∧
    PushLibrary p live response bias move sp (r 15) m n ∧
    PushHeap p live remaining fn move response bias sp guard r m n

/-- The RV64 run records both the interpreter's item and the
verifier's caller return, including the status and releases. -/
def PayloadRun (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word)
    (bias sp low fn move : Word)
    (payload : List UInt8) (verdict : Bool) : Prop :=
  ∃ s t u buf fresh ptr,
    Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
      ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
    Pushed p live response (bias + coreRV64EvalScriptBase) move sp buf fresh ptr payload s t ∧
    CheckedTrace p t u ∧
    ThroughCleanup p remaining response (bias + coreRV64VerifyScriptBase) sp fresh ptr
      (word payload.length) u
      (Returned r remaining m sp low verdict (pushStatus (Script.castToBool payload) verdict))

end RV64.Verify

namespace X86.Verify

/-- The x86-64 verifier receives the original script bytes and the
selected input's witness representation, with the allocator,
copy and release contracts at the linked call sites. -/
def PayloadEntry (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word) (f : Flags)
    (bias sp low fs ret move : Word)
    (pk : List UInt8) (n : Nat) (flags : Script.Flags) (items : List (List UInt8)) : Prop :=
  ∃ canary data stop,
    Context p m bias sp fs (r 9) canary ∧
    WitnessReady p m bias sp ∧
    r 4 = sp + 2632 ∧
    Link p m sp (r 9) ret ∧
    r 1 &&& 32 = 0 ∧
    (r 1).truncate 32 &&& 64 = 0 ∧
    EmptyScript p m sp (r 9) (r 7) ∧
    Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop
      pk ∧
    Span live data pk.length ∧
    DisjointRead low 136 data pk.length ∧
    UserSpan p.readable data pk.length ∧
    Span live (bias + coreAMD64EvalScriptBase + 0xd3b0)
      TokenizerImages.coreAMD64GetOp.size ∧
    Eval.Copy.Resources p live m (bias + coreAMD64EvalScriptBase + 1094) sp low
      (sp + 1984) fs canary ∧
    Span live (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript.size ∧
    Suffix p live remaining m bias sp low fs r flags items ∧
    PushLibrary p live response bias move sp low (r 9) m n ∧
    PushHeap p live remaining response bias move sp low fs r f m n

/-- The x86-64 run records both the interpreter's item and the
verifier's caller return, including the status and releases. -/
def PayloadRun (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word) (f : Flags)
    (bias sp low fs ret move : Word)
    (payload : List UInt8) (verdict : Bool) : Prop :=
  ∃ s t u buf fresh ptr,
    CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s ∧
    Pushed p live response bias move sp low fs (r 9) buf fresh ptr payload s t ∧
    CheckedTrace p t u ∧
    ThroughCleanup p remaining response (bias + coreAMD64VerifyScriptBase) sp fresh ptr
      (word payload.length) u
      (Returned r remaining m sp low fs ret verdict
        (pushStatus (Script.castToBool payload) verdict))

end X86.Verify

namespace RV64.Execute

open RV64.NewEngine
open BtcLean.Impl.Btcd.RiscV (State)

/-- The RV64 constructor receives the selected input with an
empty scriptSig and the full locking script. The machine disables
witness checks. Conversion calls depend on the reached states. -/
def PayloadEntry (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (old ra : Word) {i count : Nat}
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0)
    (pk : List UInt8) : Prop :=
    Setup p live old m ∧
    ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0 ∧
    ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0 ∧
    r 2 = old + 200 ∧
    Objects p live respond old r m ∧
    (∀ vm pair t, ViaPair p live respond old vm pair r m t →
      Clear old vm 440 ∧ Clear old pair 48) ∧
    StackClear live old ∧
    ParserImage p live m old (r 27) ∧
    ParseInput p live m old (r 27) e.script e.cap [] ∧
    ParseInput p live m old (r 27) (r 10) (r 12) pk ∧
    r 11 = word pk.length ∧
    StackSetup p live old m ∧
    StackAllocations p live respond old r m ∧
    ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0 ∧
    ((r 15).truncate 32).zeroExtend 64 &&& 4096 = 0 ∧
    Transaction p live old (r 13) ∧
    r 1 &&& ~~~1 = r 1 ∧
    Images p live old m ∧
    Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size) ∧
    Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size) ∧
    Span p.readable btcdRV64OpcodesBase (256 * 32) ∧
    (∀ vm pair main alt s,
      Returned p live respond old vm pair main alt r m e.script 0 e.cap s →
      DispatchStack p live old vm main ∧ DisjointRead (dispatchBase old) 472 main (24 * 1003) ∧
        Clear old main 24) ∧
    DropImages p live old m ∧
    CheckImages p live old m ∧
    ra &&& ~~~1 = ra ∧
    ∀ vm pair main alt s,
      Returned p live respond old vm pair main alt r m e.script 0 e.cap s →
      PayloadCalls p live respond m old vm main ra (r 27) (invoke s ra)

end RV64.Execute

namespace X86.Execute

open X86.NewEngine

/-- The x86-64 constructor receives the selected input with an
empty scriptSig and the full locking script. The machine disables
witness checks. Conversion calls depend on the reached states. -/
def PayloadEntry (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs ra : Word) {i count : Nat}
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count 0)
    (pk : List UInt8) : Prop :=
    Setup p live old m ∧
    (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false ∧
    (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false ∧
    r 4 = old + 200 ∧
    r 46 = 0 ∧
    r 47 = 0 ∧
    Objects p live respond old fs r f m ∧
    (∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      ClearAt true old vm 440 ∧ ClearAt true old pair 48) ∧
    StackClearAt true live old ∧
    ParserImage p live m old (r 14) ∧
    ParseInput p live m old (r 14) e.script e.cap [] ∧
    ParseInput p live m old (r 14) (r 0) (r 1) pk ∧
    r 3 = word pk.length ∧
    StackSetup p live old m ∧
    StackAllocations p live respond old fs r f m ∧
    (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false ∧
    (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = false ∧
    Transaction p live old (r 7) ∧
    (readLE m (r 4) 8).toNat < 2 ^ 47 ∧
    Images p live old m ∧
    DispatchImages p live old m ∧
    (∀ vm pair main alt s,
      Returned p live respond old fs vm pair main alt r f m e.script 0 e.cap s →
      DisjointRead main (24 * 1003) (child old) 440) ∧
    DropImages p live old m ∧
    CheckImages p live old m ∧
    ra.toNat < 2 ^ 47 ∧
    ∀ vm pair main alt s,
      Returned p live respond old fs vm pair main alt r f m e.script 0 e.cap s →
      PayloadCalls p live respond m old fs vm main (r 5) ra (r 14) (invoke s ra)

end X86.Execute

namespace Spend

open BtcLean.Script BtcLean.Impl.Btcd

/-- For an empty scriptSig and a single locking push of one to 520
bytes, all four linked runs give the same verdict as scriptCheck.
The verdict is true precisely when the pushed value is true and no
unexpected witness is present. Each btcd run records whether the
constructor rejected the input or passed control to Execute. -/
theorem agree_payload {flags : BtcLean.Script.Flags} {coins : List Coin}
    {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin} {op : UInt8} {tail : List UInt8}
    {token : Token}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (parse : Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (limit : token.data.length ≤ 520)
    {pr px cr cx : Permissions} {mr mx nr nx : Memory} {gr gx vr vx : Nat → Word}
    {fg fv : X86.Flags} {grsp gxsp grlink gxlink gxfs : Word}
    {vrbias vrsp vrlow fn moveR vxbias vxsp low vxfs ret moveX : Word}
    {keepR keepX liveR liveX endR endX : Word → Prop}
    {runR coreRunR : RiscV.State → Option RiscV.State}
    {runX coreRunX : X86.State → Option X86.State}
    (er : Entry (DataAccess pr.readable) mr grsp (gr 13) (gr 14) i tx.body.inputs.val.length 0)
    (ex : Entry (UserSpan px.readable) mx gxsp (gx 7) (gx 6) i tx.body.inputs.val.length 0)
    (goR : if flags.witness then
        if (tx.inputWitness i).isEmpty then
          RV64.Execute.PayloadAbsentEntry pr keepR runR mr gr grsp grlink er (op :: tail) flags
        else
          RV64.NewEngine.UnexpectedEntry pr keepR runR mr gr grsp er (op :: tail)
            (tx.inputWitness i).length flags
      else RV64.Execute.PayloadEntry pr keepR runR mr gr grsp grlink er (op :: tail))
    (goX : if flags.witness then
        if (tx.inputWitness i).isEmpty then
          X86.Execute.PayloadAbsentEntry px keepX runX mx gx fg gxsp gxfs gxlink ex
            (op :: tail) flags
        else
          X86.NewEngine.UnexpectedEntry px keepX runX mx gx fg gxsp gxfs ex (op :: tail)
            (tx.inputWitness i).length flags
      else X86.Execute.PayloadEntry px keepX runX mx gx fg gxsp gxfs gxlink ex (op :: tail))
    (coreR : RV64.Verify.PayloadEntry cr liveR endR coreRunR nr vr vrbias vrsp vrlow fn moveR
      (op :: tail) token.data.length flags (tx.inputWitness i))
    (coreX : X86.Verify.PayloadEntry cx liveX endX coreRunX nx vx fv vxbias vxsp low vxfs ret moveX
      (op :: tail) token.data.length flags (tx.inputWitness i)) :
    ∃ verdict : Bool, verdict = scriptCheck flags coins i tx ∧
      verdict = (castToBool token.data && !(flags.witness && !(tx.inputWitness i).isEmpty)) ∧
      (if flags.witness && !(tx.inputWitness i).isEmpty then
        RV64.NewEngine.UnexpectedVerdict pr keepR runR mr gr grsp verdict ∧
        X86.NewEngine.UnexpectedVerdict px keepX runX mx gx fg gxsp gxfs ex.script ex.cap
          (tx.inputWitness i).length verdict
      else
        RV64.Execute.PayloadRun pr keepR runR mr gr grsp er.script er.cap grlink verdict ∧
        X86.Execute.PayloadRun px keepX runX mx gx fg gxsp gxfs ex.script ex.cap gxlink verdict) ∧
      RV64.Verify.PayloadRun cr liveR endR coreRunR nr vr vrbias vrsp vrlow fn moveR
        token.data verdict ∧
      X86.Verify.PayloadRun cx liveX endX coreRunX nx vx fv vxbias vxsp low vxfs ret moveX
        token.data verdict := by
  obtain ⟨canary, data, stop, ctx, warm, stack, link, off, minimal, unlock, locking,
    span, gap, read, reader, copy, image, suffix, lib, heap⟩ := coreX
  have hash := suffix.valid
  refine ⟨scriptCheck flags coins i tx, rfl,
    scriptCheck_payload flags ordered selected spent sig pk parse (payloadLength parse limit)
      pos limit, ?_, ?_, ?_⟩
  · by_cases on : flags.witness = true
    · rw [ite_eq_left on] at goR goX
      by_cases empty : (tx.inputWitness i).isEmpty = true
      · rw [ite_eq_left empty] at goR goX
        rw [ite_eq_right (by simp [empty])]
        exact ⟨RV64.Execute.returns_payloadAbsent flags ordered selected spent sig pk parse
          pos limit on (hash on) empty er goR,
          X86.Execute.returns_payloadAbsent flags ordered selected spent sig pk parse
            pos limit on (hash on) empty ex goX⟩
      rw [ite_eq_right empty] at goR goX
      rw [ite_eq_left (by simp [on, empty])]
      have present : 0 < (tx.inputWitness i).length := by
        cases h : tx.inputWitness i <;> simp [h] at empty ⊢
      exact ⟨RV64.Execute.returns_payloadUnexpected flags ordered selected spent sig pk parse
        pos limit on (hash on) present er goR,
        X86.Execute.returns_payloadUnexpected flags ordered selected spent sig pk parse
          pos limit on (hash on) present ex goX⟩
    rw [ite_eq_right on] at goR goX
    have off : flags.witness = false := Bool.eq_false_iff.mpr on
    rw [ite_eq_right (by simp [off])]
    constructor
    · obtain ⟨env, clean, pushOnly, stack, runtime, apart, free, image, first, second,
        size, support, allocations, minimal, witness, src, even, images, code, dispatch,
        table, outside, drop, checks, link, calls⟩ := goR
      exact RV64.Execute.returns_payload flags ordered selected spent sig pk parse pos limit
        (.inl off) env er clean pushOnly stack runtime apart free image first second size
        support allocations minimal witness src even images code dispatch table outside drop
        checks grlink link calls
    obtain ⟨env, clean, pushOnly, stack, lo, hi, runtime, apart, free, image, first, second,
      size, support, allocations, minimal, witness, src, canonical, images, code, outside,
      drop, checks, link, calls⟩ := goX
    exact X86.Execute.returns_payload flags ordered selected spent sig pk parse pos limit
      (.inl off) env ex clean pushOnly stack lo hi runtime apart free image first second size
      support allocations minimal witness src canonical images code outside drop checks
      gxlink link calls
  · obtain ⟨guard, canary, data, stop, loaded, frames, env, runtime, ready, stack, link,
      off, minimal, unlock, locking, space, reach, apart, readable, object, script, text,
      maximum, copy, suffix, lib, heap⟩ := coreR
    exact RV64.Verify.returns_payload (flags := flags) ordered selected spent sig pk parse
      pos limit loaded frames env runtime ready stack link off minimal unlock locking space
      reach apart readable object script text maximum copy suffix lib heap
  exact X86.Verify.returns_payload (flags := flags) ordered selected spent sig pk parse
    pos limit ctx warm stack link off minimal unlock locking span gap read reader copy image
    suffix lib heap

end Spend

end BtcLean.Impl.ISA
