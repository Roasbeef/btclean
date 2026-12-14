import BtcLean.Impl.ISA.X86.ExecuteDupRun
import BtcLean.Impl.ISA.X86.ExecuteSplitSpend
import BtcLean.Impl.ISA.Spend.Dup

/-!
  # An x86-64 btcd spend with an inherited item and OP_DUP

  The caller selects a nonempty scriptSig push and the one-byte
  scriptPubKey OP_DUP. The machine uses zero verification flags.

  Checked claims:
  * The constructor returns the very engine consumed by Execute.
  * At the public return Execute leaves one item and reports the
    truth of the unlocking bytes, as specified by scriptCheck.
-/


namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {old data g : Word} {slots size n : Nat} {live : Word → Prop} {heap : Memory}
    {s t : State} {pk : List UInt8}
variable {u w : State} {bytes sig rest : List UInt8} {pos start cap count : Nat}
  {bp ra pair alt script sigCap index ordinal : Word} {token : Script.Token}

open BtcLean.Impl.ISA.RV64.Execute (Plain)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {respond : State → Option State} {limit : Word} {first : Script.Token}

/-- The constructor uses the ordinary two-script calling convention.
The locking dispatch additionally needs the DupN image, stack guard
clearance and separation of the nested frame. -/
def DupEntry (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs ra : Word) {i count n : Nat}
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count n)
    (sig : List UInt8) : Prop :=
  SplitPushEntry p live respond m r f old fs ra e sig [118] ∧
  Loaded live old m btcdAMD64DupNBase btcdAMD64DupN
    (UserSpan p.executable btcdAMD64DupNBase btcdAMD64DupN.size) ∧
  (readLE m (r 14 + 16) 8).toNat < (dupBase (child old) + 128).toNat ∧
  ∀ vm pair main alt s,
    Returned p live respond old fs vm pair main alt r f m e.script (word sig.length) e.cap s →
    DupFrame p live old vm main 1003

open BtcLean.Script in
/-- For an unlocking push and a locking OP_DUP, the linked return
agrees with scriptCheck when the specification has witness checking
off or the selected witness is empty. -/
theorem returns_dup (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlocking : input.scriptSig.code.val = sig)
    (locking : coin.output.scriptPubKey.code.val = [118])
    (unlock : Spend.PushSequence sig [first])
    (sigSmall : sig.length ≤ 10000)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i tx.body.inputs.val.length sig.length)
    (entry : DupEntry p live respond m r f old fs ra e sig) :
    SplitPushRun p live respond m r f old fs e.script (word sig.length) e.cap ra
      (scriptCheck flags coins i tx) := by
  obtain ⟨base, helper, room, deep⟩ := entry
  obtain ⟨_, env, zero, stack, low, high, canonical, runtime, apart, free, image, src, ctx,
    length, support, allocations, txData, images, code, drop, checks, link, calls⟩ := base
  obtain ⟨valid, parsed, push, pos, limit⟩ := unlock.singleRead
  have nonempty : sig ≠ [] := List.ne_nil_of_length_pos valid
  have off (bit : Nat) : (((r 8).truncate 32).zeroExtend 64).getLsbD bit = false := by
    rw [zero]
    simp
  have initial := newEngineFirstPush (sig := sig) (bytes := sig)
    env e (off 5) (off 10) (.inl (off 0)) stack low high runtime apart free image src ctx
    length sigSmall (by decide) support allocations (off 8) (off 12) txData canonical images code
    (fun a b c d t ret => (calls a b c d t ret).1) ra
    (ite_eq_right nonempty).symm valid parsed push limit
  simp only [ite_eq_right nonempty] at initial
  obtain ⟨_, vm, pair, main, alt, s, ret, _, u, _, req⟩ := initial
  obtain ⟨outside, replies⟩ := calls vm pair main alt s ret
  obtain ⟨clear, headers⟩ := objectsClear ret
    (fun a b c via => ⟨(apart a b c via).1.clear, (apart a b c via).2.clear⟩)
  have verdict : scriptCheck flags coins i tx = castToBool first.data := by
    rw [Spend.scriptCheck_dup flags ordered selected spent unlocking locking unlock sigSmall
      (by simp)]
    rcases allowed with disabled | empty
    · simp [disabled, Spend.pushTruth]
    simp [empty, Spend.pushTruth]
  rw [verdict]
  refine ⟨vm, pair, main, alt, s, ret, ?_⟩
  obtain ⟨_, _, _, _, h⟩ := id ret
  exact req.executeDup h env images image src ctx code helper (deep vm pair main alt s ret)
    room clear
    (fun a n span gap => (free a n span gap).clear) headers outside drop checks (off 5)
    link length valid pos sigSmall limit replies

end BtcLean.Impl.ISA.X86.Execute
