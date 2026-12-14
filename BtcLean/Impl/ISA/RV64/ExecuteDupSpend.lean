import BtcLean.Impl.ISA.RV64.ExecuteDupRun
import BtcLean.Impl.ISA.RV64.ExecuteSplitSpend
import BtcLean.Impl.ISA.Spend.Dup

/-!
  # OP_DUP on a single inherited item in btcd RV64

  NewEngine parses both scripts and returns a live engine.
  Execute copies the first payload's slice header, tests that copy
  and leaves the depth at one.

  Checked claims:
  * For a single unlocking push and the one-byte locking script
    OP_DUP, the linked caller receives the independent Script verdict.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index value : Word} {step u w : State}


/-- The ordinary two-script entry supplies the constructor and
conversion contracts. DupN additionally needs its linked image,
stack guard clearance and space to save its arguments and link. -/
def DupEntry (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (m : Memory) (r : Nat → Word) (old ra : Word) {i count n : Nat}
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i count n)
    (bytes : List UInt8) : Prop :=
  SplitPushEntry p live respond m r old ra e bytes [118] ∧
  Loaded live old m btcdRV64DupNBase btcdRV64DupN
    (TextAccess p btcdRV64DupNBase btcdRV64DupN.size) ∧
  (∀ a k, Span live a k → DisjointRead old 296 a k →
    DisjointRead (dupBase (dispatchBase old)) 156 a k) ∧
  (readLE m (r 27 + 16) 8).toNat < (dupBase (dispatchBase old) + 128).toNat ∧
  ∀ vm pair main alt s,
    Returned p live respond old vm pair main alt r m e.script (word bytes.length) e.cap s →
    DupFrame p (dispatchBase old) vm main 1003

open BtcLean.Script in
/-- With zero machine flags and no unexpected witness in the
specification, the linked constructor and Execute return the
selected scriptCheck verdict for an unlocking push and OP_DUP. -/
theorem returns_dup (flags : BtcLean.Script.Flags) {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = bytes) (locking : coin.output.scriptPubKey.code.val = [118])
    (unlock : Spend.PushSequence bytes [token]) (sigSmall : bytes.length ≤ 10000)
    (allowed : flags.witness = false ∨ (tx.inputWitness i).isEmpty = true)
    (e : Spend.Entry (DataAccess p.readable) m old (r 13) (r 14) i
      tx.body.inputs.val.length bytes.length)
    (entry : DupEntry p live respond m r old ra e bytes) :
    SplitPushRun p live respond m r old e.script (word bytes.length) e.cap ra
      (scriptCheck flags coins i tx) := by
  obtain ⟨base, helper, extra, space, deeper⟩ := entry
  obtain ⟨_, env, zero, stack, runtime, apart, free, image, first, second, length,
    support, allocations, src, even, images, code, dispatch, table, drop, checks, link,
    calls⟩ := base
  obtain ⟨nonempty, _⟩ := unlock.singleRead
  have nz : word bytes.length ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat eq
    simp [word] at len
    omega
  have off (bit : Word) : ((r 15).truncate 32).zeroExtend 64 &&& bit = 0 := by
    rw [zero]
    simp
  have room : (readLE m (r 27 + 16) 8).toNat < (old + 128).toNat := by
    have low := first.access.layout.read.1
    have high := env.read.1
    have guard := image.room
    have eq := congrArg BitVec.toNat (child_top old)
    rw [BitVec.toNat_add] at eq ⊢
    change ((child old).toNat + 224) % 2 ^ 64 = old.toNat at eq
    change _ < (old.toNat + 128) % 2 ^ 64
    omega
  obtain ⟨vm, pair, main, alt, s, ret⟩ :=
    returns_unlessHash (sig := bytes) env e (.inl nz) (off 32) (off 1024) (.inl (off 1))
      stack first.access.guard room runtime apart free image first second length sigSmall
      (by decide) support allocations (off 256) (off 4096) src even
  obtain ⟨away, frame, array, responses⟩ := calls vm pair main alt s ret
  have verdict : scriptCheck flags coins i tx = Script.castToBool token.data := by
    rw [Spend.scriptCheck_dup flags ordered selected spent sig locking unlock sigSmall
      (by simp)]
    rcases allowed with off | empty
    · simp [off, Spend.pushTruth]
    simp [empty, Spend.pushTruth]
  rw [verdict]
  exact ⟨vm, pair, main, alt, s, ret,
    executeDup ret env images image first second code dispatch helper extra space
      (deeper vm pair main alt s ret) table stack free apart away frame array drop checks
      (off 32) link length unlock sigSmall responses⟩

end BtcLean.Impl.ISA.RV64.Execute
