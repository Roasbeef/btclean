import BtcLean.Impl.ISA.X86.ExecutePushRun
import BtcLean.Impl.ISA.X86.ExecutePushEntry

/-!
  # The x86-64 btcd spend of a nonempty sequence of data pushes

  The locking script contains only nonempty direct or prefixed data
  pushes. This rules out the P2SH template even at script length 23.
  The constructor's engine supplies the stack and the script backing
  array for every checked Step, the final pop and the public return.

  Checked claims:
  * NewEngine and Execute agree with scriptCheck on the same selected
    input and coin, with an empty scriptSig and no unexpected witness.
  * The post-pop depth is one less than the original count of pushes.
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

/-- The linked constructor returns an engine on which the public
Execute call returns the specified verdict through its checked RET. -/
def PushSequenceRun (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs script cap ra : Word)
    (depth : Nat) (verdict : Bool) : Prop :=
  ∃ vm pair main alt s,
    Returned p live respond old fs vm pair main alt r f m script 0 cap s ∧
    PushSequenceReturn p live respond m old fs vm (r 5) ra (r 14) (invoke s ra) depth verdict

/-- The caller supplies a script view, the constructor and execution
images, frame separation and runtime responses for reached calls. -/
def PushSequenceInputs (p : Permissions) (live : Word → Prop)
    (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs ra : Word) {i count : Nat}
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count 0)
    (pk : List UInt8) (depth : Nat) : Prop :=
  Setup p live old m ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false ∧
  (((r 8).truncate 32).zeroExtend 64).getLsbD 8 = false ∧
  r 4 = old + 200 ∧ r 46 = 0 ∧ r 47 = 0 ∧ (readLE m (r 4) 8).toNat < 2 ^ 47 ∧
  Objects p live respond old fs r f m ∧
  (∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
    ClearAt true old vm 440 ∧ ClearAt true old pair 48) ∧
  StackClearAt true live old ∧ ParserImage p live m old (r 14) ∧
  ParseInput p live m old (r 14) e.script e.cap [] ∧
  ParseInput p live m old (r 14) (r 0) (r 1) pk ∧
  r 3 = word pk.length ∧
  StackSetup p live old m ∧ StackAllocations p live respond old fs r f m ∧
  Transaction p live old (r 7) ∧ Images p live old m ∧ DispatchImages p live old m ∧
  DropImages p live old m ∧ CheckImages p live old m ∧ ra.toNat < 2 ^ 47 ∧
  ∀ vm pair main alt s, Returned p live respond old fs vm pair main alt r f m e.script 0 e.cap s →
    DisjointRead main (24 * 1003) (child old) 440 ∧
    PushSequenceCalls p live respond m old fs vm main (r 5) ra (r 14) (invoke s ra) depth

/-- Ordinary entry disables the WITNESS bit in the linked engine. -/
def PushSequenceEntry (p : Permissions) (live : Word → Prop)
    (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs ra : Word) {i count : Nat}
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count 0)
    (pk : List UInt8) (depth : Nat) : Prop :=
  (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = false ∧
  PushSequenceInputs p live respond m r f old fs ra e pk depth

open BtcLean.Script in
/-- With an empty unlocking script and only nonempty data pushes on
the locking script, the ordinary engine returns scriptCheck's verdict
whenever the specification has no unexpected witness. -/
theorem returns_pushSequence (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : Spend.PushSequence bytes tokens) (size : bytes.length ≤ 10000)
    (depth : tokens.length ≤ 1000) (nonempty : 0 < bytes.length)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i tx.body.inputs.val.length 0)
    (entry : PushSequenceEntry p live respond m r f old fs ra e bytes tokens.length) :
    PushSequenceRun p live respond m r f old fs e.script e.cap ra tokens.length
      (scriptCheck flags coins i tx) := by
  obtain ⟨witness, env, clean, pushOnly, minimal, stack, low, high, canonical, runtime, apart,
    free, image, first, second, length, support, allocations, src, images, code, drop, checks,
    link, calls⟩ := entry
  have nonzero : r 3 ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat (length.symm.trans eq)
    simp [word] at len
    omega
  have room : (readLE m (r 14 + 16) 8).toNat < (old + 136).toNat := by
    have top : old + 136 = child old + 368 := by
      conv => lhs; lhs; rw [← child_top old]
      rw [BitVec.add_assoc]
      rfl
    rw [top]
    exact enough (region second.access.layout.write env.write) image.room (by decide)
  obtain ⟨vm, pair, main, alt, s, ret⟩ :=
    returns_unlessHash (sig := []) env e (.inr nonzero) clean pushOnly (.inr seq.noTemplates.1)
      stack low high second.access.guard room runtime apart free image first second length
      (by decide) size support allocations minimal witness src canonical
  obtain ⟨outside, run⟩ := calls vm pair main alt s ret
  have verdict : scriptCheck flags coins i tx = Spend.pushTruth tokens := by
    rw [Spend.scriptCheck_pushSequence flags ordered selected spent sig pk seq size depth]
    rcases allowed with off | empty
    · simp [off]
    simp [empty]
  rw [verdict]
  exact ⟨vm, pair, main, alt, s, ret,
    executePushVerdict ret env images image second code stack
      (fun a n span gap => (free a n span gap).clear)
      (fun a b c via => ⟨(apart a b c via).1.clear, (apart a b c via).2.clear⟩)
      outside length nonempty size seq depth drop checks clean link run⟩

end BtcLean.Impl.ISA.X86.Execute
