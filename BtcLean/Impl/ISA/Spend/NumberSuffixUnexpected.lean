import BtcLean.Impl.ISA.Spend.NumberSuffixAgreement
import BtcLean.Impl.ISA.RV64.EngineUnexpected
import BtcLean.Impl.ISA.X86.EngineWitnessUnexpected

/-!
  # Four linked rejections for a positive constant with an unexpected witness

  The selected input has an empty scriptSig and a nonempty witness.
  The spent script is OP_1 through OP_16 followed by zero through
  201 OP_NOPs. Both btcd constructors inspect the selected witness
  length. Core sees the same witness through its vector emptiness
  test. Neither path needs to examine the witness item contents.

  Checked claims:
  * With P2SH and WITNESS enabled the independent scriptCheck and
    all four checked executions reject the same selected input.
  * Both btcd constructors return error 63 before Execute. Both
    Core verifiers reach their checked cleanup and return false.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions DataAccess)
open BtcLean.Impl.ISA.X86 (UserSpan)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

namespace RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV (State)

/-- The RV64 constructor sees the selected witness length, empty
scriptSig, locking script and the two witness-related flag bits. -/
def UnexpectedEntry (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (sp : Word) {i count : Nat}
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i count 0)
    (pk : List UInt8) (items : Nat) (flags : Script.Flags) : Prop :=
  Setup p live sp m ∧ e.WitnessFields live items ∧
  ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0 ∧
  ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0 ∧
  ((r 15).truncate 32).zeroExtend 64 &&& 256 = 0 ∧
  ((r 15).truncate 32).zeroExtend 64 &&& 4096 = (if flags.witness then 4096 else 0) ∧
  ((r 15).truncate 32).zeroExtend 64 &&& 1 = (if flags.p2sh then 1 else 0) ∧
  r 2 = sp + 200 ∧ (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat ∧
  Objects p live respond sp r m ∧
  (∀ vm pair t, ViaPair p live respond sp vm pair r m t →
    Clear sp vm 440 ∧ Clear sp pair 48) ∧
  StackClear live sp ∧ ParserImage p live m sp (r 27) ∧
  ParseInput p live m sp (r 27) e.script e.cap [] ∧
  ParseInput p live m sp (r 27) (r 10) (r 12) pk ∧ r 11 = word pk.length ∧
  StackSetup p live sp m ∧ StackAllocations p live respond sp r m ∧
  BuildWitness.Image p live m sp ∧ WitnessRuntime p live respond sp r m ∧ r 1 &&& ~~~1 = r 1

/-- The constructor returns the copied error. For every Execute
continuation the observed verdict of this return is the given bit. -/
def UnexpectedVerdict (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (sp : Word) (v : Bool) : Prop :=
  UnexpectedRun p live respond sp r m ∧
  ∀ t, Unexpected live m sp r t → ∀ execute : Word → Bool,
    (if t.regs 11 = 0 then execute (t.regs 10) else false) = v

end RV64.NewEngine

namespace X86.NewEngine

/-- The x86-64 constructor sees the selected witness length, empty
scriptSig, locking script and the two witness-related flag bits. -/
def UnexpectedEntry (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (sp fs : Word) {i count : Nat}
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count 0)
    (pk : List UInt8) (items : Nat) (flags : Script.Flags) : Prop :=
  Setup p live sp m ∧ e.WitnessFields live items ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = flags.witness ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = flags.p2sh ∧
  r 4 = sp + 200 ∧ r 46 = 0 ∧ r 47 = 0 ∧ (readLE m (r 4) 8).toNat < 2 ^ 47 ∧
  Objects p live respond sp fs r f m ∧
  (∀ vm pair t, ViaPair p live respond sp fs vm pair r f m t →
    ClearAt true sp vm 440 ∧ ClearAt true sp pair 48) ∧
  StackClearAt true live sp ∧ ParserImage p live m sp (r 14) ∧
  ParseInput p live m sp (r 14) e.script e.cap [] ∧
  ParseInput p live m sp (r 14) (r 0) (r 1) pk ∧ r 3 = word pk.length ∧
  StackSetup p live sp m ∧ StackAllocations p live respond sp fs r f m ∧
  WitnessImage p live m sp ∧ WitnessRuntime p live respond sp fs r f m

/-- The constructor returns the copied error. For every Execute
continuation the observed verdict of this return is the given bit. -/
def UnexpectedVerdict (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (sp fs script cap : Word) (items : Nat)
    (v : Bool) : Prop :=
  Unexpected p live respond sp fs r f m script 0 cap items ∧
  ∀ t, WitnessRejected live m r sp fs t → ∀ execute : Word → Bool,
    (if t.regs 3 = 0 then execute (t.regs 0) else false) = v

end X86.NewEngine

namespace Spend

open BtcLean.Script BtcLean.Impl.Btcd

/-- With P2SH and WITNESS on and an unexpected nonempty witness,
both btcd constructors and both Core verifiers return the false
verdict of scriptCheck for the same selected input, empty scriptSig,
positive constant and legal OP_NOP suffix. -/
theorem agree_numberSuffixUnexpected {flags : BtcLean.Script.Flags} {coins : List Coin}
    {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin} {op : UInt8} {n count : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = op :: List.replicate count 97)
    (limit : count ≤ 201)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (hash : flags.p2sh = true) (on : flags.witness = true)
    (present : (tx.inputWitness i).isEmpty = false)
    {pr px cr cx : Permissions} {mr mx nr nx : Memory} {gr gx vr vx : Nat → Word}
    {fg fv : X86.Flags} {grsp gxsp gxfs : Word}
    {vrbias vrsp vrlow fn vxbias vxsp low vxfs ret : Word}
    {keepR keepX liveR liveX endR endX : Word → Prop}
    {runR coreRunR : RiscV.State → Option RiscV.State}
    {runX coreRunX : X86.State → Option X86.State}
    (er : Entry (DataAccess pr.readable) mr grsp (gr 13) (gr 14) i tx.body.inputs.val.length 0)
    (ex : Entry (UserSpan px.readable) mx gxsp (gx 7) (gx 6) i tx.body.inputs.val.length 0)
    (goR : RV64.NewEngine.UnexpectedEntry pr keepR runR mr gr grsp er
      (op :: List.replicate count 97) (tx.inputWitness i).length flags)
    (goX : X86.NewEngine.UnexpectedEntry px keepX runX mx gx fg gxsp gxfs ex
      (op :: List.replicate count 97) (tx.inputWitness i).length flags)
    (coreR : RV64.Verify.NumberSuffixEntry count cr liveR endR coreRunR nr vr vrbias vrsp vrlow fn
      op n flags (tx.inputWitness i))
    (coreX : X86.Verify.NumberSuffixEntry count cx liveX endX coreRunX nx vx fv vxbias vxsp low
      vxfs ret op n flags (tx.inputWitness i)) :
    ∃ verdict : Bool, verdict = scriptCheck flags coins i tx ∧ verdict = false ∧
      RV64.NewEngine.UnexpectedVerdict pr keepR runR mr gr grsp verdict ∧
      X86.NewEngine.UnexpectedVerdict px keepX runX mx gx fg gxsp gxfs ex.script ex.cap
        (tx.inputWitness i).length verdict ∧
      RV64.Verify.PositiveRun cr liveR endR coreRunR nr vr vrbias vrsp vrlow fn n verdict ∧
      X86.Verify.PositiveRun cx liveX endX coreRunX nx vx fv vxbias vxsp low vxfs ret
        n verdict := by
  have reject : scriptCheck flags coins i tx = false := by
    rw [scriptCheck_numberSuffix flags ordered selected spent sig pk limit pos bound opcode,
      on, present]
    rfl
  have observed : 0 < (tx.inputWitness i).length := by
    apply List.length_pos_iff_ne_nil.mpr
    intro empty
    rw [empty] at present
    contradiction
  obtain ⟨plain, absent⟩ := noTemplates_numberSuffix count opcode bound
  have length : (op :: List.replicate count (97 : UInt8)).length = count + 1 := by simp
  have small : (op :: List.replicate count (97 : UInt8)).length ≤ 10000 := by rw [length]; omega
  have nonempty : word (op :: List.replicate count (97 : UInt8)).length ≠ 0 := by
    rw [length]
    intro eq
    have zero := congrArg BitVec.toNat eq
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : count + 1 < 2 ^ 64)] at zero
    exact Nat.succ_ne_zero count zero
  refine ⟨scriptCheck flags coins i tx, rfl, reject, ?_, ?_, ?_, ?_⟩
  · obtain ⟨env, fields, clean, push, minimal, witness, p2sh, stack, room, runtime,
      apart, free, image, first, second, size, support, allocations, helper, box, even⟩ := goR
    refine ⟨RV64.NewEngine.returns_unexpected (sig := []) env er (.inr (size ▸ nonempty))
      clean push plain absent stack first.access.guard room runtime apart free image first second
      size (by decide) small support allocations minimal ?_ ?_ fields observed helper box even, ?_⟩
    · rw [witness, on]
      decide
    · rw [p2sh, hash]
      decide
    intro t result execute
    obtain ⟨_, _, _, _, tab, _⟩ := result
    rw [tab, reject]
    exact ite_eq_right (by decide)
  · obtain ⟨env, fields, clean, push, minimal, witness, p2sh, stack, lo, hi, canonical, runtime,
      apart, free, image, first, second, size, support, allocations, helper, box⟩ := goX
    refine ⟨X86.NewEngine.returns_unexpected (sig := []) env ex fields observed
      (.inr (size ▸ nonempty)) clean push minimal (witness.trans on) (p2sh.trans hash)
      plain absent stack lo hi canonical runtime apart free image first second size (by decide)
      small support allocations helper box, ?_⟩
    intro t result execute
    obtain ⟨_, _, _, _, _, _, _, _, tab, _⟩ := result
    rw [tab, reject]
    exact ite_eq_right (by decide)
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
