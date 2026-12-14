import BtcLean.Impl.ISA.Spend.ZeroOverLimitAgreement
import BtcLean.Impl.ISA.Spend.NumberSuffixAgreement
import BtcLean.Impl.ISA.RV64.ExecuteNumberOverLimit
import BtcLean.Impl.ISA.X86.ExecuteOverNumber
import BtcLean.Impl.ISA.RV64.VerifyNumberOverLimit
import BtcLean.Impl.ISA.X86.VerifyOverNumber

/-!
  # Four checked rejections at the first excess OP_NOP after a positive number

  Each constructor and dispatcher uses the same entry conditions as
  for OP_0 except for the leading opcode and the positive push. The
  push needs a separate byte allocation. The last NOP fails before
  either client can test the truth of that byte. The x86-64 Core
  entry retains its existing witness and template requirements.

  Checked claims:
  * With empty scriptSig and OP_1 through OP_16 followed by exactly
    202 OP_NOPs, the four machines agree with scriptCheck on rejection.
  * Both btcd constructors succeed, and Execute returns error 15
    after a number allocation and an error conversion.
  * Each Core verifier releases both allocations and returns false
    with optional status six.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span DataAccess TextAccess)
open BtcLean.Impl.ISA.X86 (UserSpan)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

namespace RV64.Execute

open BtcLean.Impl.Btcd.RiscV (State)
open BtcLean.Impl.ISA.RV64.NewEngine

/-- The RV64 btcd positive push needs the linked integer helper,
the byte descriptor, stack space and a payload allocation. The
runtime copies the count error after the push. -/
def NumberOverEntry (p : Permissions) (live : Word → Prop)
    (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (old ra : Word) {i count : Nat}
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count 0)
    (op : UInt8) (n : Nat) : Prop :=
  OverEntry op p live respond m r old ra e ∧
  Loaded live old m btcdRV64PushIntBase btcdRV64PushInt
    (TextAccess p btcdRV64PushIntBase btcdRV64PushInt.size) ∧
  Loaded live old m btcdRV64ByteTypeBase btcdRV64ByteType
    (Span p.readable btcdRV64ByteTypeBase btcdRV64ByteType.size) ∧
  (readLE m (r 27 + 16) 8).toNat < (dispatchBase old).toNat ∧
  ∀ vm pair main alt s, Returned p live respond old vm pair main alt r m e.script 0 e.cap s →
    NumberOverCalls p live respond m s.mem old vm main ra (r 27) op n (invoke s ra)

end RV64.Execute

namespace X86.Execute

open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)

/-- The x86-64 btcd positive push needs the linked integer helper,
the byte descriptor, stack space and a payload allocation. The
runtime copies the count error after the push. -/
def NumberOverEntry (p : Permissions) (live : Word → Prop)
    (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs ra : Word) {i count : Nat}
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count 0)
    (op : UInt8) : Prop :=
  OverEntry op p live respond m r f old fs ra e ∧
  Loaded live old m btcdAMD64PushIntBase btcdAMD64PushInt
    (UserSpan p.executable btcdAMD64PushIntBase btcdAMD64PushInt.size) ∧
  Loaded live old m btcdAMD64ByteTypeBase btcdAMD64ByteType
    (UserSpan p.readable btcdAMD64ByteTypeBase btcdAMD64ByteType.size) ∧
  (readLE m (r 14 + 16) 8).toNat < (numberBase old + 120).toNat ∧
  ∀ vm pair main alt s, Returned p live respond old fs vm pair main alt r f m e.script 0 e.cap s →
    NumberOverCalls p live respond old fs vm main (r 14) (invoke s ra)

end X86.Execute

namespace RV64.Verify

open BtcLean.Impl.Btcd.RiscV (State)
open BtcLean.Impl.ISA.TokenizerImages
open Eval.Numeric (Both owned retained)

/-- The RV64 Core verifier receives the interpreter inputs for
the entire script and runtime contracts for two allocations
and their matching releases. -/
def NumberOverEntry (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word) (bias sp low fn : Word)
    (op : UInt8) (n : Nat) : Prop :=
  ∃ guard canary data stop, Loaded p m bias sp (r 15) fn ∧ Frames p sp ∧
    Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary ∧
    Memset.Runtime p fn response ∧ WitnessReady p m bias sp ∧
    r 2 = sp + 720 ∧ r 1 &&& ~~~1 = r 1 ∧ r 13 &&& 32 = 0 ∧
    EmptyScript p m sp (r 15) (r 10) ∧
    Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 11) data stop
      (op :: List.replicate 202 97) ∧
    DisjointRead low 144 (r 11) 32 ∧ DisjointRead low 144 data 203 ∧
    Span p.readable data 203 ∧ Span live (r 11) 32 ∧ Span live data 203 ∧
    DataAccess p.readable
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * 18)) 4 ∧
    Span live (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size ∧
    DisjointRead low 144 (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size ∧
    Span live (bias + coreRV64EvalScriptBase + 0xa50a) coreRV64GetOp.size ∧
    (r 15 ≠ 0 → DisjointRead low 144 (r 15) 4) ∧
    Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n ∧
    (∀ a, remaining a → live a) ∧
    Span remaining (bias + coreRV64VerifyScriptBase) verdictCode.size ∧
    LoadedText p remaining m sp (r 15) (bias + coreRV64SizedDeleteBase) coreRV64SizedDelete ∧
    Span remaining guard 8 ∧ Span remaining sp 720 ∧ (r 15 ≠ 0 → Span remaining (r 15) 4) ∧
    PositiveHeap p live remaining fn response bias sp low guard r m

/-- Core RV64 releases both allocations on the count error and
reports status six if requested. -/
def NumberOverRun (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word) (bias sp low fn : Word)
    (verdict : Bool) : Prop :=
  ∃ s t buf fresh,
    Memset.Via p fn response [sp + 217, sp + 258, sp + 345, sp + 386]
      ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
    Both p live response (bias + coreRV64EvalScriptBase + 1318) low buf fresh s t ∧
    Number.Allocation live p buf ∧ StackMove.Allocation (owned live buf) p fresh ∧
    Eval.OverItem (retained live low) s.regs s.mem (child sp) fresh buf (buf + 1) t ∧
    ThroughCleanup p remaining response (bias + coreRV64VerifyScriptBase) sp fresh buf 1 t
      (Returned r remaining m sp low verdict 6)

end RV64.Verify

namespace X86.Verify

open Eval.Numeric (Both owned)

/-- Core x86-64 releases both allocations on the count error and
reports status six if requested. -/
def NumberOverRun (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word) (f : Flags)
    (bias sp low fs ret : Word) (n : Nat) (verdict : Bool) : Prop :=
  ∃ s t buf fresh,
    CheckedTrace p ⟨bias + coreAMD64VerifyScriptBase, r, f, m, fs⟩ s ∧
    Both p live response (bias + coreAMD64EvalScriptBase + 1094) low buf fresh s t ∧
    Number.Allocation live p buf ∧ StackMove.Allocation (owned live buf) p fresh ∧
    Eval.CountFailure
      (fun out => Core.Output.Holds out fresh buf (buf + 1) (Script.ScriptNum.encode n))
      live s.regs s.mem low sp fs (r 9) (bias + coreAMD64VerifyScriptBase + 523) fresh t ∧
    ThroughCleanup p remaining response (bias + coreAMD64VerifyScriptBase) sp fresh buf 1 t
      (Returned r remaining m sp low fs ret verdict 6)

end X86.Verify

namespace Spend

open BtcLean.Script BtcLean.Impl.Btcd

/-- For a selected input with an empty scriptSig spending OP_1 through
OP_16 followed by 202 OP_NOPs, both btcd constructors succeed and both
Execute calls return error 15. Both Core verifiers return false with
optional status six. All four runs agree with scriptCheck. -/
theorem agree_numberOverLimit {flags : BtcLean.Script.Flags} {coins : List Coin}
    {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin} {op : UInt8} {n : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = op :: List.replicate 202 97)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    {pr px cr cx : Permissions} {mr mx nr nx : Memory} {gr gx vr vx : Nat → Word}
    {fg fv : X86.Flags} {grsp gxsp grlink gxlink gxfs : Word}
    {vrbias vrsp vrlow fn vxbias vxsp low vxfs ret : Word}
    {keepR keepX liveR liveX endR endX : Word → Prop}
    {runR coreRunR : RiscV.State → Option RiscV.State}
    {runX coreRunX : X86.State → Option X86.State}
    (er : Entry (DataAccess pr.readable) mr grsp (gr 13) (gr 14) i tx.body.inputs.val.length 0)
    (ex : Entry (UserSpan px.readable) mx gxsp (gx 7) (gx 6) i tx.body.inputs.val.length 0)
    (goR : RV64.Execute.NumberOverEntry pr keepR runR mr gr grsp grlink er op n)
    (goX : X86.Execute.NumberOverEntry px keepX runX mx gx fg gxsp gxfs gxlink ex op)
    (coreR : RV64.Verify.NumberOverEntry cr liveR endR coreRunR nr vr vrbias vrsp vrlow fn op n)
    (coreX : X86.Verify.NumberSuffixEntry 202 cx liveX endX coreRunX nx vx fv vxbias vxsp low
      vxfs ret op n flags (tx.inputWitness i)) :
    ∃ verdict : Bool, verdict = scriptCheck flags coins i tx ∧ verdict = false ∧
      RV64.Execute.NumberOverRun pr keepR runR mr gr grsp er.script er.cap grlink verdict ∧
      X86.Execute.NumberOverRun px keepX runX mx gx fg gxsp gxfs ex.script ex.cap gxlink verdict ∧
      RV64.Verify.NumberOverRun cr liveR endR coreRunR nr vr vrbias vrsp vrlow fn verdict ∧
      X86.Verify.NumberOverRun cx liveX endX coreRunX nx vx fv vxbias vxsp low vxfs ret
        n verdict := by
  refine ⟨scriptCheck flags coins i tx, rfl,
    scriptCheck_numberOverLimit flags ordered selected spent sig pk pos bound opcode,
    ?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨env, clean, pushOnly, minimal, witness, stack, room, runtime, apart, free,
      first, second, size, support, alloc, src, even, images, code, dispatch, table, drop,
      link⟩, push, elem, deeper, calls⟩ := goR
    exact RV64.Execute.returns_numberOverLimit flags ordered selected spent sig pk pos bound opcode
      env er clean pushOnly minimal witness stack room runtime apart free first second size
      support alloc src even images code dispatch push elem deeper table drop grlink link calls
  · obtain ⟨⟨env, clean, pushOnly, minimal, witness, stack, lo, hi, room, runtime, apart, free,
      first, second, size, support, alloc, src, canonical, images, code, drop, link⟩,
      push, elem, deeper, calls⟩ := goX
    exact X86.Execute.returns_numberOverLimit flags ordered selected spent sig pk pos bound opcode
      env ex clean pushOnly minimal witness stack lo hi room runtime apart free first second size
      support alloc src canonical images code push elem deeper drop gxlink link calls
  · obtain ⟨guard, canary, data, stop, loaded, frames, env, runtime, ready, stack, link,
      off, unlock, locking, reach, keep, readable, object, script, read, table, safe,
      reader, status, num, subset, verifier, release, key, frame, slot, heap⟩ := coreR
    exact RV64.Verify.returns_numberOverLimit flags ordered selected spent sig pk pos bound opcode
      loaded frames env runtime ready stack link off unlock locking reach keep readable object
      script read table safe reader status num subset verifier release key ⟨frame, slot⟩ heap
  obtain ⟨canary, data, stop, ctx, warm, stack, link, off, unlock, locking, inputs, num, suffix,
    heap⟩ := coreX
  exact X86.Verify.returns_numberOverLimit (flags := flags) ordered selected spent sig pk
    pos bound opcode ctx warm stack link off unlock locking inputs num suffix heap

end Spend

end BtcLean.Impl.ISA
