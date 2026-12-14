import BtcLean.Impl.ISA.X86.ExecutePushSpend
import BtcLean.Impl.ISA.X86.EngineWitnessAbsent

/-!
  # A sequence of x86-64 data pushes with witness checks enabled

  A nonempty sequence of direct or prefixed nonempty data pushes
  excludes both templates. With an empty selected witness, the linked
  witness helper returns nil. Execute then receives the constructed engine
  and follows the ordinary push path.

  Checked claims:
  * The constructor reads the empty witness of this selected input.
  * The final Boolean decides between a nil error and ErrEvalFalse.
  * Both returns agree with scriptCheck on the same input and coin.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old fs ra : Word} {respond : State → Option State} {f : Flags}
  {bytes : List UInt8} {tokens : List Script.Token}

/-- The constructor sees an empty selected witness and the same
P2SH and WITNESS bits as scriptCheck. Its returned engine has room
for Execute's frame and the runtime supplies the reached conversions. -/
def PushSequenceAbsentEntry (p : Permissions) (live : Word → Prop)
    (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs ra : Word) {i count : Nat}
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count 0)
    (pk : List UInt8) (depth : Nat) (flags : Script.Flags) : Prop :=
  e.WitnessFields live 0 ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = flags.witness ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = flags.p2sh ∧
  Loaded live old m btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram
    (UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size) ∧
  Loaded live old m btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram
    (UserSpan p.executable btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram.size) ∧
  PushSequenceInputs p live respond m r f old fs ra e pk depth

open BtcLean.Script in
/-- With WITNESS and P2SH enabled and an empty selected witness,
a nonempty sequence of data pushes gives the scriptCheck verdict
through the checked constructor and Execute returns. -/
theorem returns_pushSequenceAbsent (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : Spend.PushSequence bytes tokens) (size : bytes.length ≤ 10000)
    (depth : tokens.length ≤ 1000) (nonempty : 0 < bytes.length)
    (on : flags.witness = true) (hash : flags.p2sh = true)
    (empty : (tx.inputWitness i).isEmpty = true)
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i tx.body.inputs.val.length 0)
    (entry : PushSequenceAbsentEntry p live respond m r f old fs ra e bytes tokens.length flags) :
    PushSequenceRun p live respond m r f old fs e.script e.cap ra tokens.length
      (scriptCheck flags coins i tx) := by
  obtain ⟨observed, witness, p2sh, build, test, env, clean, pushOnly, minimal, stack, low, high,
    canonical, runtime, apart, free, image, first, second, length, support, allocations,
    src, images, code, drop, checks, link, calls⟩ := entry
  have nonzero : r 3 ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat (length.symm.trans eq)
    simp [word] at len
    omega
  obtain ⟨ordinary, absent⟩ := seq.noTemplates
  obtain ⟨vm, pair, main, alt, s, ret⟩ :=
    returns_witnessAbsent (sig := []) env e observed (.inr nonzero) clean pushOnly minimal
      (witness.trans on) (p2sh.trans hash) ordinary absent stack low high canonical runtime apart
      free image first second length (by decide) size support allocations build test src
  obtain ⟨outside, run⟩ := calls vm pair main alt s ret
  have verdict : scriptCheck flags coins i tx = Spend.pushTruth tokens := by
    rw [Spend.scriptCheck_pushSequence flags ordered selected spent sig pk seq size depth]
    simp [empty]
  rw [verdict]
  exact ⟨vm, pair, main, alt, s, ret,
    executePushVerdict ret env images image second code stack
      (fun a n span gap => (free a n span gap).clear)
      (fun a b c via => ⟨(apart a b c via).1.clear, (apart a b c via).2.clear⟩)
      outside length nonempty size seq depth drop checks clean link run⟩

end BtcLean.Impl.ISA.X86.Execute
