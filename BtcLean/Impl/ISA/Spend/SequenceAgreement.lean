import BtcLean.Impl.ISA.RV64.VerifySequenceSpend
import BtcLean.Impl.ISA.X86.VerifySequenceSpend
import BtcLean.Impl.ISA.Spend.PushSequenceBtcd

/-!
  # Four linked verdicts for a sequence of nonempty pushes

  The clients execute the same locking bytes on the selected input.
  The independent evaluator gives both the entire resulting stack
  and the truth of the last element. Each Core machine must release
  the actual occupied slots, including after a false result.

  Checked claims:
  * All four verdicts equal scriptCheck on this domain.
  * The last payload determines legacy truth for any of the four
    push encodings, up to the script, item and depth limits.
  * An unexpected witness causes rejection even if the top is true.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span DataAccess)
open BtcLean.Impl.ISA.X86 (UserSpan)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

namespace RV64.Verify

open BtcLean.Impl.Btcd.RiscV (State)
/-- The RV64 verifier receives the original script bytes and the
selected input's witness representation, with the allocator,
copy and release contracts at the linked call sites. -/
def SequenceEntry (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word)
    (bias sp low fn move : Word)
    (pk : List UInt8) (tokens : List Script.Token)
    (flags : Script.Flags) (items : List (List UInt8)) : Prop :=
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
    PairTables p live m bias sp (r 15) ∧
    (∀ token ∈ tokens, PairLibrary p live bias move sp (r 15) m token.data.length) ∧
    SequenceResources p live remaining fn move response bias sp guard r m tokens

/-- The RV64 run records the interpreter's ordered stack and the
verifier's caller return, including the status and releases. -/
def SequenceRun (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word)
    (bias sp low fn move : Word)
    (tokens : List Script.Token) (verdict : Bool) : Prop :=
  ∃ s t u array capacity stack,
    Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
      ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
    SequencePushed p live response bias move sp array capacity stack tokens s t ∧
    CheckedTrace p t u ∧
    ThroughStack p remaining response (bias + coreRV64VerifyScriptBase) sp array
      capacity stack u
      (Returned r remaining m sp low verdict (pushStatus (Spend.pushTruth tokens) verdict))

end RV64.Verify

namespace X86.Verify

/-- The x86-64 verifier receives the original script bytes and the
selected input's witness representation, with the allocator,
copy and release contracts at the linked call sites. -/
def SequenceEntry (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word) (f : Flags)
    (bias sp low fs ret move : Word)
    (data stop : Word) (pk : List UInt8) (tokens : List Script.Token)
    (flags : Script.Flags) (items : List (List UInt8)) : Prop :=
  ∃ canary,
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
    SequenceRuntime p live remaining response bias move sp low fs canary data stop r f m pk tokens

/-- The x86-64 run records the interpreter's ordered stack and the
verifier's caller return, including the status and releases. -/
def SequenceRun (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word) (f : Flags)
    (bias sp low fs ret move : Word)
    (data stop : Word) (pk : List UInt8) (tokens : List Script.Token) (verdict : Bool) : Prop :=
  ∃ s t u array capacity stack,
    CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s ∧
    SequencePushed p live response bias move sp low fs (r 9) data stop pk
      array capacity stack tokens s t ∧
    CheckedTrace p t u ∧
    ThroughStack p remaining response (bias + coreAMD64VerifyScriptBase) sp array
      capacity stack u
      (Returned r remaining m sp low fs ret verdict
        (pushStatus (Spend.pushTruth tokens) verdict))

end X86.Verify

namespace Spend

open BtcLean.Script BtcLean.Impl.Btcd

/-- Given an empty scriptSig and one to 1,000 complete nonempty
locking pushes, the selected input has the same verdict in both
clients on both architectures. Each payload has at most 520 bytes
and the complete program has at most 10,000 bytes. -/
theorem agree_pushSequence {flags : BtcLean.Script.Flags} {coins : List Coin}
    {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin} {op : UInt8}
    {tail : List UInt8} {tokens : List Token}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (seq : PushSequence (op :: tail) tokens) (small : (op :: tail).length ≤ 10000)
    (limit : tokens.length ≤ 1000)
    {pr px cr cx : Permissions} {mr mx nr nx : Memory} {gr gx vr vx : Nat → Word}
    {fg fv : X86.Flags} {grsp gxsp grlink gxlink gxfs : Word}
    {vrbias vrsp vrlow fn moveR vxbias vxsp low vxfs ret moveX : Word}
    {data stop : Word} {keepR keepX liveR liveX endR endX : Word → Prop}
    {runR coreRunR : RiscV.State → Option RiscV.State}
    {runX coreRunX : X86.State → Option X86.State}
    (er : Entry (DataAccess pr.readable) mr grsp (gr 13) (gr 14) i tx.body.inputs.val.length 0)
    (ex : Entry (UserSpan px.readable) mx gxsp (gx 7) (gx 6) i tx.body.inputs.val.length 0)
    (goR : if flags.witness then
        if (tx.inputWitness i).isEmpty then
          RV64.Execute.PushSequenceAbsentEntry pr keepR runR mr gr grsp grlink er
            (op :: tail) tokens.length flags
        else
          RV64.NewEngine.UnexpectedEntry pr keepR runR mr gr grsp er (op :: tail)
            (tx.inputWitness i).length flags
      else RV64.Execute.PushSequenceEntry pr keepR runR mr gr grsp grlink er
        (op :: tail) tokens.length)
    (goX : if flags.witness then
        if (tx.inputWitness i).isEmpty then
          X86.Execute.PushSequenceAbsentEntry px keepX runX mx gx fg gxsp gxfs gxlink ex
            (op :: tail) tokens.length flags
        else
          X86.NewEngine.UnexpectedEntry px keepX runX mx gx fg gxsp gxfs ex (op :: tail)
            (tx.inputWitness i).length flags
      else X86.Execute.PushSequenceEntry px keepX runX mx gx fg gxsp gxfs gxlink ex
        (op :: tail) tokens.length)
    (coreR : RV64.Verify.SequenceEntry cr liveR endR coreRunR nr vr vrbias vrsp vrlow fn moveR
      (op :: tail) tokens flags (tx.inputWitness i))
    (coreX : X86.Verify.SequenceEntry cx liveX endX coreRunX nx vx fv vxbias vxsp low vxfs ret moveX
      data stop (op :: tail) tokens flags (tx.inputWitness i)) :
    ∃ verdict : Bool, verdict = scriptCheck flags coins i tx ∧
      verdict = (pushTruth tokens && !(flags.witness && !(tx.inputWitness i).isEmpty)) ∧
      (if flags.witness && !(tx.inputWitness i).isEmpty then
        RV64.NewEngine.UnexpectedVerdict pr keepR runR mr gr grsp verdict ∧
        X86.NewEngine.UnexpectedVerdict px keepX runX mx gx fg gxsp gxfs ex.script ex.cap
          (tx.inputWitness i).length verdict
      else
        RV64.Execute.PushSequenceRun pr keepR runR mr gr grsp er.script er.cap grlink
          tokens.length verdict ∧
        X86.Execute.PushSequenceRun px keepX runX mx gx fg gxsp gxfs ex.script ex.cap gxlink
          tokens.length verdict) ∧
      RV64.Verify.SequenceRun cr liveR endR coreRunR nr vr vrbias vrsp vrlow fn moveR
        tokens verdict ∧
      X86.Verify.SequenceRun cx liveX endX coreRunX nx vx fv vxbias vxsp low vxfs ret moveX
        data stop (op :: tail) tokens verdict := by
  obtain ⟨canary, ctx, warm, stack, link, off, minimal, unlock, locking,
    span, gap, read, reader, copy, image, suffix, runtime⟩ := coreX
  obtain ⟨verdict, check, value, _, runs⟩ :=
    agree_btcdPushSequence (flags := flags) ordered selected spent sig pk seq small
      limit (by simp) suffix.valid er ex goR goX
  subst verdict
  refine ⟨_, rfl, value, runs, ?_, ?_⟩
  · obtain ⟨guard, canary, data, stop, loaded, frames, env, runtime, ready, stack, link,
      off, minimal, unlock, locking, space, reach, apart, readable, object, script, text,
      maximum, copy, suffix, tables, library, heap⟩ := coreR
    exact RV64.Verify.returns_sequence (flags := flags) ordered selected spent sig pk seq small
      limit loaded frames env runtime ready stack link off minimal
      unlock locking space reach apart readable object script text maximum copy suffix
      tables library heap
  exact X86.Verify.returns_sequence (flags := flags) ordered selected spent sig pk seq small
    limit ctx warm stack link off minimal unlock locking span gap read
    reader copy image suffix runtime

end Spend

end BtcLean.Impl.ISA
