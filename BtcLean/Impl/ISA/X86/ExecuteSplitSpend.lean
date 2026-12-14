import BtcLean.Impl.ISA.X86.ExecuteSplitRun
import BtcLean.Impl.ISA.Spend.SplitPush

/-!
  # The x86-64 btcd spend with one push in each script

  The selected input supplies the unlocking item. The supplied coin
  supplies the locking item. Both are nonempty and within the consensus
  element size bound. Each script may use a direct or prefixed push.

  Checked claims:
  * The four-allocation constructor returns the engine used by Execute.
  * The reached first and second Step calls have separate cursors and
    share the item stack.
  * Execute returns the selected Script verdict and leaves depth one.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}

variable {bp index : Word} {w : State} {d slots : Nat}

variable {sig : List UInt8} {first second : Script.Token}

open BtcLean.Impl.ISA.RV64.Execute (Plain completedStep completedStep_framed)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {protect : Word → Prop} {heap : Memory} {buf : Word} {pk : List UInt8}

/-- A checked constructor return is followed by the checked Execute
path from the same engine and the caller's original return link. -/
def SplitPushRun (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs script len sigCap ra : Word)
    (verdict : Bool) : Prop :=
  ∃ vm pair main alt s, Returned p live respond old fs vm pair main alt r f m script len sigCap s ∧
    SplitPushReturn p live respond m old fs vm (r 5) ra (r 14) (invoke s ra) verdict

/-- The selected input header and the locking slice represent separate
programs. The caller supplies the protected images, allocation and
conversion responses and zero machine flags. -/
def SplitPushEntry (p : Permissions) (live : Word → Prop)
    (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (f : Flags) (old fs ra : Word) {i count n : Nat}
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count n)
    (sig pk : List UInt8) : Prop :=
  n = sig.length ∧ Setup p live old m ∧ (r 8).truncate 32 = 0 ∧
  r 4 = old + 200 ∧ r 46 = 0 ∧ r 47 = 0 ∧ (readLE m (r 4) 8).toNat < 2 ^ 47 ∧
  Objects p live respond old fs r f m ∧
  (∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
    ClearAt true old vm 440 ∧ ClearAt true old pair 48) ∧
  StackClearAt true live old ∧ ParserImage p live m old (r 14) ∧
  ParseInput p live m old (r 14) e.script e.cap sig ∧
  ParseInput p live m old (r 14) (r 0) (r 1) pk ∧
  r 3 = word pk.length ∧
  StackSetup p live old m ∧ StackAllocations p live respond old fs r f m ∧
  Transaction p live old (r 7) ∧ Images p live old m ∧ DispatchImages p live old m ∧
  DropImages p live old m ∧ CheckImages p live old m ∧ ra.toNat < 2 ^ 47 ∧
  ∀ vm pair main alt s,
    Returned p live respond old fs vm pair main alt r f m e.script (word sig.length) e.cap s →
    DisjointRead main (24 * 1003) (child old) 440 ∧
    SplitPushCalls p live respond m old fs vm pair main (r 5) ra (r 14) (invoke s ra)

open BtcLean.Script in
/-- With one nonempty push in each script, the linked constructor
and public method return the independent selected scriptCheck result.
The machine flags are zero. The specification permits witness checking
when the selected witness is empty. -/
theorem returns_splitPush (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlocking : input.scriptSig.code.val = sig) (locking : coin.output.scriptPubKey.code.val = pk)
    (unlock : Spend.PushSequence sig [first]) (lock : Spend.PushSequence pk [second])
    (sigSmall : sig.length ≤ 10000) (pkSmall : pk.length ≤ 10000)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    (e : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i tx.body.inputs.val.length sig.length)
    (entry : SplitPushEntry p live respond m r f old fs ra e sig pk) :
    SplitPushRun p live respond m r f old fs e.script (word sig.length) e.cap ra
      (scriptCheck flags coins i tx) := by
  obtain ⟨_, env, zero, stack, low, high, canonical, runtime, apart, free, image, src, ctx,
    length, support, allocations, txData, images, code, drop, checks, link, calls⟩ := entry
  obtain ⟨valid, parsed, push, _, limit⟩ := unlock.singleRead
  have nonempty : sig ≠ [] := List.ne_nil_of_length_pos valid
  have off (bit : Nat) : (((r 8).truncate 32).zeroExtend 64).getLsbD bit = false := by
    rw [zero]
    simp
  have initial := newEngineFirstPush (sig := sig) (bytes := sig)
    env e (off 5) (off 10) (.inl (off 0)) stack low high runtime apart free image src ctx
    length sigSmall pkSmall support allocations (off 8) (off 12) txData canonical images code
    (fun a b c d t ret => (calls a b c d t ret).1) ra
    (ite_eq_right nonempty).symm valid parsed push limit
  simp only [ite_eq_right nonempty] at initial
  obtain ⟨_, vm, pair, main, alt, s, ret, _, u, _, req⟩ := initial
  obtain ⟨outside, replies⟩ := calls vm pair main alt s ret
  obtain ⟨clear, headers⟩ := objectsClear ret
    (fun a b c via => ⟨(apart a b c via).1.clear, (apart a b c via).2.clear⟩)
  have verdict : scriptCheck flags coins i tx = castToBool second.data := by
    rw [Spend.scriptCheck_splitPush flags ordered selected spent unlocking locking unlock lock
      sigSmall pkSmall]
    rcases allowed with disabled | empty
    · simp [disabled]
    simp [empty]
  rw [verdict]
  refine ⟨vm, pair, main, alt, s, ret, ?_⟩
  obtain ⟨_, _, _, _, h⟩ := ret
  exact req.executeSplitPush h env images image src ctx code clear
    (fun a n span gap => (free a n span gap).clear) headers outside drop checks (off 5)
    link length valid lock sigSmall pkSmall replies

end BtcLean.Impl.ISA.X86.Execute
