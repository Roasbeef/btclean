import BtcLean.Impl.ISA.X86.ExecuteDepthRun
import BtcLean.Impl.ISA.X86.EngineParseComplete
import BtcLean.Impl.ISA.Spend.PushSequenceOverLimit

/-!
  # The x86-64 btcd spend with 1,001 data pushes

  The ordinary constructor receives an empty scriptSig and a
  fully encoded locking script. Its 1,003-slot main allocation
  accommodates the first excess push. Execute needs a single
  error conversion and returns without testing the top item.

  Checked claims:
  * The linked constructor succeeds and Execute returns the
    stack-size error at exactly 1,001 complete nonempty pushes.
  * The observed nil test agrees with scriptCheck on the same
    selected input and spent coin.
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

/-- The returned engine executes the locking script, reaches
depths 1,000 and 1,001, and forwards the copied error to its caller. -/
def PushOverLimitRun (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs script cap ra : Word)
    (bytes : List UInt8) (tokens : List Script.Token) (verdict : Bool) : Prop :=
  ∃ vm pair main alt s,
    Returned p live respond old fs vm pair main alt r f m script 0 cap s ∧
    DepthReturn p live respond m old fs vm main (r 5) ra (r 14) (r 0) 1 bytes (r 1).toNat
      tokens (invoke s ra) verdict

/-- The caller represents both scripts, with CLEANSTACK, SIGPUSHONLY,
MINIMALDATA and WITNESS off. The runtime handles constructor allocation
and the reached stack-size error conversion. -/
def PushOverLimitEntry (p : Permissions) (live : Word → Prop)
    (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs ra : Word) {i count : Nat}
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count 0)
    (pk : List UInt8) : Prop :=
  (((r 8).truncate 32).zeroExtend 64).getLsbD 12 = false ∧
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
  DepthImages p live old m ∧ ra.toNat < 2 ^ 47 ∧
  ∀ vm pair main alt s, Returned p live respond old fs vm pair main alt r f m e.script 0 e.cap s →
    DisjointRead main (24 * 1003) (child old) 440 ∧
    ∃ protect, RejectLive live protect old vm ∧ Runtime p respond protect (invoke s ra)

open BtcLean.Script in
/-- With an empty unlocking script and 1,001 complete data pushes,
the ordinary constructor succeeds and Execute returns error 16.
The verdict equals scriptCheck for all specification flags because
the depth error precedes the final Boolean and witness checks. -/
theorem returns_pushSequenceOverLimit (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = bytes)
    (seq : Spend.PushSequence bytes tokens) (size : bytes.length ≤ 10000)
    (depth : tokens.length = 1001)
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i tx.body.inputs.val.length 0)
    (entry : PushOverLimitEntry p live respond m r f old fs ra e bytes) :
    PushOverLimitRun p live respond m r f old fs e.script e.cap ra bytes tokens
      (scriptCheck flags coins i tx) := by
  obtain ⟨witness, env, clean, pushOnly, minimal, stack, low, high, canonical, runtime, apart,
    free, image, first, second, length, support, allocations, src, images, code, box,
    link, calls⟩ := entry
  have nonempty : 0 < bytes.length := List.length_pos_of_ne_nil fun h => by
    rw [seq.nil_iff.mp h] at depth
    contradiction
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
  obtain ⟨outside, _, regions, run⟩ := calls vm pair main alt s ret
  rw [Spend.scriptCheck_pushSequenceOverLimit flags ordered selected spent sig pk seq size depth]
  exact ⟨vm, pair, main, alt, s, ret,
    executePushOverLimit ret env images image second code stack
      (fun a n span gap => (free a n span gap).clear)
      (fun a b c via => ⟨(apart a b c via).1.clear, (apart a b c via).2.clear⟩)
      outside rfl length rfl size seq depth box ra link regions run⟩

end BtcLean.Impl.ISA.X86.Execute
