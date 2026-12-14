import BtcLean.Impl.ISA.RV64.VerifyPairSpend
import BtcLean.Impl.ISA.X86.VerifyPairSpend
import BtcLean.Impl.ISA.Spend.PushSequenceBtcd

/-!
  # Four linked verdicts for two nonempty data pushes

  Each machine sees the selected coin's locking script and an empty
  scriptSig. The two encodings and payload lengths can differ. Both
  Core machines relocate the first header, scan the second payload
  and release both items and their array. An unexpected witness can
  stop btcd before Execute even when Core rejects a false top first.

  Checked claims:
  * All four verdicts equal scriptCheck for two complete pushes of
    1 to 520 bytes each, including negative zero in either position.
  * The second payload must cast to true and the selected witness
    must be empty if witness verification is enabled.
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
def PairEntry (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word)
    (bias sp low fn move : Word)
    (pk : List UInt8) (token item : Script.Token)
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
    PushLibrary p live response bias move sp (r 15) m token.data.length ∧
    PairTables p live m bias sp (r 15) ∧
    PairLibrary p live bias move sp (r 15) m item.data.length ∧
    PairResources p live remaining fn move response bias sp guard data stop r m token item

/-- The RV64 run records the interpreter's two items and the
verifier's caller return, including the status and releases. -/
def PairRun (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word)
    (bias sp low fn move : Word)
    (first second : List UInt8) (verdict : Bool) : Prop :=
  ∃ s t u ptr dest array addr,
    Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
      ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
    PairPushed p live response (bias + coreRV64EvalScriptBase) move sp
      ptr dest array addr first second s t ∧
    CheckedTrace p t u ∧
    ThroughPair p remaining response (bias + coreRV64VerifyScriptBase) sp array ptr addr
      first.length second.length u
      (Returned r remaining m sp low verdict (pushStatus (Script.castToBool second) verdict))

end RV64.Verify

namespace X86.Verify

/-- The x86-64 verifier receives the original script bytes and the
selected input's witness representation, with the allocator,
copy and release contracts at the linked call sites. -/
def PairEntry (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word) (f : Flags)
    (bias sp low fs ret move : Word)
    (pk rest : List UInt8) (token item : Script.Token)
    (flags : Script.Flags) (items : List (List UInt8)) : Prop :=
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
    PushLibrary p live response bias move sp low (r 9) m token.data.length ∧
    PairRuntime p live remaining response bias move sp low fs canary data stop r f m
      pk.length token item rest

/-- The x86-64 run records the interpreter's two items and the
verifier's caller return, including the status and releases. -/
def PairRun (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word) (f : Flags)
    (bias sp low fs ret move : Word)
    (first second : List UInt8) (verdict : Bool) : Prop :=
  ∃ s t u ptr dest array addr,
    CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s ∧
    PairPushed p live response bias move sp low fs (r 9)
      ptr dest array addr first second s t ∧
    CheckedTrace p t u ∧
    ThroughPair p remaining response (bias + coreAMD64VerifyScriptBase) sp array ptr addr
      first.length second.length u
      (Returned r remaining m sp low fs ret verdict
        (pushStatus (Script.castToBool second) verdict))

end X86.Verify

namespace Spend

open BtcLean.Script BtcLean.Impl.Btcd

/-- With empty scriptSig and two complete nonempty locking pushes
of at most 520 bytes each, all four machines return scriptCheck.
The second payload determines the verdict unless a nonempty witness
is unexpected, in which case all four reject. -/
theorem agree_pair {flags : BtcLean.Script.Flags} {coins : List Coin}
    {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin} {op next : UInt8}
    {tail rest : List UInt8} {token item : Token}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (parse : Token.read op tail = some (token, next :: rest))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (readNext : Token.read next rest = some (item, []))
    (positive : 0 < item.data.length) (limit : item.data.length ≤ 520)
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
          RV64.Execute.PushSequenceAbsentEntry pr keepR runR mr gr grsp grlink er
            (op :: tail) 2 flags
        else
          RV64.NewEngine.UnexpectedEntry pr keepR runR mr gr grsp er (op :: tail)
            (tx.inputWitness i).length flags
      else RV64.Execute.PushSequenceEntry pr keepR runR mr gr grsp grlink er
        (op :: tail) 2)
    (goX : if flags.witness then
        if (tx.inputWitness i).isEmpty then
          X86.Execute.PushSequenceAbsentEntry px keepX runX mx gx fg gxsp gxfs gxlink ex
            (op :: tail) 2 flags
        else
          X86.NewEngine.UnexpectedEntry px keepX runX mx gx fg gxsp gxfs ex (op :: tail)
            (tx.inputWitness i).length flags
      else X86.Execute.PushSequenceEntry px keepX runX mx gx fg gxsp gxfs gxlink ex
        (op :: tail) 2)
    (coreR : RV64.Verify.PairEntry cr liveR endR coreRunR nr vr vrbias vrsp vrlow fn moveR
      (op :: tail) token item flags (tx.inputWitness i))
    (coreX : X86.Verify.PairEntry cx liveX endX coreRunX nx vx fv vxbias vxsp low vxfs ret moveX
      (op :: tail) (next :: rest) token item flags (tx.inputWitness i)) :
    ∃ verdict : Bool, verdict = scriptCheck flags coins i tx ∧
      verdict = (castToBool item.data && !(flags.witness && !(tx.inputWitness i).isEmpty)) ∧
      (if flags.witness && !(tx.inputWitness i).isEmpty then
        RV64.NewEngine.UnexpectedVerdict pr keepR runR mr gr grsp verdict ∧
        X86.NewEngine.UnexpectedVerdict px keepX runX mx gx fg gxsp gxfs ex.script ex.cap
          (tx.inputWitness i).length verdict
      else
        RV64.Execute.PushSequenceRun pr keepR runR mr gr grsp er.script er.cap grlink
          2 verdict ∧
        X86.Execute.PushSequenceRun px keepX runX mx gx fg gxsp gxfs ex.script ex.cap gxlink
          2 verdict) ∧
      RV64.Verify.PairRun cr liveR endR coreRunR nr vr vrbias vrsp vrlow fn moveR
        token.data item.data verdict ∧
      X86.Verify.PairRun cx liveX endX coreRunX nx vx fv vxbias vxsp low vxfs ret moveX
        token.data item.data verdict := by
  obtain ⟨canary, data, stop, ctx, warm, stack, link, off, minimal, unlock, locking,
    span, gap, read, reader, copy, image, suffix, lib, heap⟩ := coreX
  have seq := PushSequence.cons parse pos bound (PushSequence.cons readNext positive limit .nil)
  have small := RV64.Verify.pairLength parse bound readNext limit
  obtain ⟨verdict, check, value, _, runs⟩ :=
    agree_btcdPushSequence (flags := flags) ordered selected spent sig pk seq small
      (by simp) (by simp) suffix.valid er ex goR goX
  subst verdict
  refine ⟨_, rfl, value, runs, ?_, ?_⟩
  · obtain ⟨guard, canary, data, stop, loaded, frames, env, runtime, ready, stack, link,
      off, minimal, unlock, locking, space, reach, apart, readable, object, script, text,
      maximum, copy, suffix, lib, tables, library, heap⟩ := coreR
    exact RV64.Verify.returns_pair (flags := flags) ordered selected spent sig pk parse
      pos bound readNext positive limit loaded frames env runtime ready stack link off minimal
      unlock locking space reach apart readable object script text maximum copy suffix lib
      tables library heap
  exact X86.Verify.returns_pair (flags := flags) ordered selected spent sig pk parse
    pos bound readNext positive limit ctx warm stack link off minimal unlock locking span gap read
    reader copy image suffix lib heap

end Spend

end BtcLean.Impl.ISA
