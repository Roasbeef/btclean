import BtcLean.Impl.ISA.Spend.PositiveAgreement
import BtcLean.Impl.ISA.RV64.ExecuteNumberSuffix
import BtcLean.Impl.ISA.X86.ExecuteNumberSuffix
import BtcLean.Impl.ISA.RV64.VerifyNumberSuffix
import BtcLean.Impl.ISA.X86.VerifyNumberSuffix

/-!
  # Four linked returns for a positive constant followed by OP_NOPs

  The four entries use one selected input, one opcode and one suffix
  length. Each machine supplies its own linked images, memory and
  runtime contracts. The btcd entries keep witness checks disabled.
  Agreement therefore requires that the independent witness test pass.

  Checked claims:
  * With empty scriptSig, OP_1 through OP_16 and zero through 201
    subsequent OP_NOPs, all four machines return true when witness
    checking is off or the selected input's witness is empty.
  * The result retains the individual checked runs and caller frames.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span DataAccess)
open BtcLean.Impl.ISA.X86 (UserSpan)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

namespace RV64.Verify

open BtcLean.Impl.Btcd.RiscV (State)
/-- Core RV64 receives the two scripts and the linked allocation
and release contracts. When witness checks apply, the witness
vector agrees with the selected input on emptiness. -/
def NumberSuffixEntry (count : Nat) (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word) (bias sp low fn : Word)
    (op : UInt8) (n : Nat) (flags : BtcLean.Script.Flags) (items : List (List UInt8)) : Prop :=
  ∃ guard canary data stop, Loaded p m bias sp (r 15) fn ∧ Frames p sp ∧
    Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary ∧
    Memset.Runtime p fn response ∧ WitnessReady p m bias sp ∧
    r 2 = sp + 720 ∧ r 1 &&& ~~~1 = r 1 ∧ r 13 &&& 32 = 0 ∧
    EmptyScript p m sp (r 15) (r 10) ∧
    Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 11) data stop
      (op :: List.replicate count 97) ∧
    DisjointRead low 144 (r 11) 32 ∧ DisjointRead low 144 data (count + 1) ∧
    Span p.readable data (count + 1) ∧ Span live (r 11) 32 ∧ Span live data (count + 1) ∧
    DataAccess p.readable
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * 18)) 4 ∧
    Span live (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size ∧
    DisjointRead low 144 (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64)
      coreRV64EvalDispatch.size ∧
    Span live (bias + coreRV64EvalScriptBase + 0xa50a) coreRV64GetOp.size ∧
    (r 15 ≠ 0 → DisjointRead low 144 (r 15) 4) ∧
    Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n ∧
    Suffix p live remaining m bias sp low guard r flags items ∧
    PositiveHeap p live remaining fn response bias sp low guard r m

end RV64.Verify

namespace X86.Verify

/-- Core x86-64 receives the two scripts and the linked numeric
and release contracts. When witness checks apply, the witness
vector agrees with the selected input on emptiness. -/
def NumberSuffixEntry (count : Nat) (p : Permissions) (live remaining : Word → Prop)
    (response : State → Option State) (m : Memory) (r : Nat → Word) (f : Flags)
    (bias sp low fs ret : Word) (op : UInt8) (n : Nat) (flags : BtcLean.Script.Flags)
    (items : List (List UInt8)) : Prop :=
  ∃ canary data stop, Context p m bias sp fs (r 9) canary ∧ WitnessReady p m bias sp ∧
    r 4 = sp + 2632 ∧ Link p m sp (r 9) ret ∧ r 1 &&& 32 = 0 ∧
    EmptyScript p m sp (r 9) (r 7) ∧
    Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop
      (op :: List.replicate count 97) ∧
    ZeroNopInputs p live m (bias + coreAMD64EvalScriptBase) sp low (r 9) (r 6)
      data (op :: List.replicate count 97).length ∧
    PushInputs p live m (bias + coreAMD64EvalScriptBase) sp low fs canary r n ∧
    Suffix p live remaining m bias sp low fs r flags items ∧
    PositiveHeap p live remaining response bias sp low fs r f m

end X86.Verify

namespace Spend

open BtcLean.Script BtcLean.Impl.Btcd

/-- For an empty selected scriptSig and OP_1 through OP_16 followed
by up to 201 OP_NOPs, the four linked executions return the true
verdict of scriptCheck when witness checking is off or the witness is
empty. Each result retains its checked returns and runtime transitions. -/
theorem agree_numberSuffix {flags : BtcLean.Script.Flags} {coins : List Coin}
    {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin} {op : UInt8} {n count : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = op :: List.replicate count 97)
    (limit : count ≤ 201)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    {pr px cr cx : Permissions} {mr mx nr nx : Memory} {gr gx vr vx : Nat → Word}
    {fg fv : X86.Flags} {grsp gxsp grlink gxlink gxfs : Word}
    {vrbias vrsp vrlow fn vxbias vxsp low vxfs ret : Word}
    {keepR keepX liveR liveX endR endX : Word → Prop}
    {runR coreRunR : RiscV.State → Option RiscV.State}
    {runX coreRunX : X86.State → Option X86.State}
    (er : Entry (DataAccess pr.readable) mr grsp (gr 13) (gr 14) i tx.body.inputs.val.length 0)
    (ex : Entry (UserSpan px.readable) mx gxsp (gx 7) (gx 6) i tx.body.inputs.val.length 0)
    (goR : RV64.Execute.NumberSuffixEntry count pr keepR runR mr gr grsp grlink er op n)
    (goX : X86.Execute.NumberSuffixEntry count px keepX runX mx gx fg gxsp gxfs gxlink ex op n)
    (coreR : RV64.Verify.NumberSuffixEntry count cr liveR endR coreRunR nr vr vrbias vrsp vrlow fn
      op n flags (tx.inputWitness i))
    (coreX : X86.Verify.NumberSuffixEntry count cx liveX endX coreRunX nx vx fv vxbias vxsp low
      vxfs ret op n flags (tx.inputWitness i)) :
    ∃ verdict : Bool, verdict = scriptCheck flags coins i tx ∧ verdict = true ∧
      RV64.Execute.PositiveRun pr keepR runR mr gr grsp er.script er.cap grlink verdict ∧
      X86.Execute.PositiveRun px keepX runX mx gx fg gxsp gxfs ex.script ex.cap gxlink verdict ∧
      RV64.Verify.PositiveRun cr liveR endR coreRunR nr vr vrbias vrsp vrlow fn n verdict ∧
      X86.Verify.PositiveRun cx liveX endX coreRunX nx vx fv vxbias vxsp low vxfs ret
        n verdict := by
  refine ⟨scriptCheck flags coins i tx, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scriptCheck_numberSuffix flags ordered selected spent sig pk limit pos bound opcode]
    rcases allowed with off | empty
    · simp [off]
    simp [empty]
  · obtain ⟨env, clean, pushOnly, minimal, witness, stack, room, runtime, apart, free,
      first, second, size, support, alloc, src, even, images, code, dispatch, push, elem,
      deeper, table, drop, checks, link, calls⟩ := goR
    exact RV64.Execute.returns_numberSuffix flags ordered selected spent sig pk
      limit pos bound opcode allowed env er clean pushOnly minimal witness stack room
      runtime apart free first
      second size support alloc src even images code dispatch push elem deeper table drop checks
      grlink link calls
  · obtain ⟨env, clean, pushOnly, minimal, witness, stack, lo, hi, room, runtime, apart, free,
      first, second, size, support, alloc, src, canonical, images, code, push, elem, deeper,
      drop, checks, link, calls⟩ := goX
    exact X86.Execute.returns_numberSuffix flags ordered selected spent sig pk
      limit pos bound opcode allowed env ex clean pushOnly minimal witness stack lo hi
      room runtime apart free
      first second size support alloc src canonical images code push elem deeper drop checks gxlink
      link calls
  · obtain ⟨guard, canary, data, stop, loaded, frames, env, runtime, ready, stack, link,
      off, unlock, locking, reach, keep, readable, object, script, read, table, safe,
      reader, status, num, suffix, heap⟩ := coreR
    exact RV64.Verify.returns_numberSuffix (flags := flags) ordered selected spent sig pk
      limit pos bound opcode loaded frames env runtime ready stack link off unlock locking reach
      keep readable object script read table safe reader status num suffix heap
  obtain ⟨canary, data, stop, ctx, warm, stack, link, off, unlock, locking, inputs, num, suffix,
    heap⟩ := coreX
  exact X86.Verify.returns_numberSuffix (flags := flags) ordered selected spent sig pk
    limit pos bound opcode ctx warm stack link off unlock locking inputs num suffix heap

end Spend

end BtcLean.Impl.ISA
