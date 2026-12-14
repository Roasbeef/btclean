import BtcLean.Impl.ISA.RV64.EnginePushReject
import BtcLean.Impl.ISA.Spend.PushOnlyFailure

/-!
  # The RV64 constructor rejects a non-push P2SH spend

  The constructor recognizes the active P2SH template and scans the
  selected unlocking script before allocating the script pair. The
  independent verifier may encounter a different failure first. Its
  verdict is still false for any witness and other consensus flags.

  Checked claims:
  * A non-push or malformed unlocking script reaches the mapped
    conversion helper and returns error 48 and a nil engine.
  * A failed token read additionally reaches the tokenizer's two
    error helpers. No script pair or execution stack is requested.
  * Skipping Execute on this error agrees with scriptCheck.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

/-- The first typed allocation and the subsequent constructor
instructions have reached the scanner entry. -/
def ViaPushEntry (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp vm : Word) (m : Memory) (r : Nat → Word)
    (data len cap : Word) (s : State) : Prop :=
  ViaObject p live respond sp (r 27) (btcdRV64NewEngineBase + 226)
    btcdRV64EngineTypeBase btcdRV64EngineType 440 vm ⟨btcdRV64NewEngineBase, r, m⟩ s ∧
  AtPush p live sp vm m r data len cap s

/-- At a reached scanner call, the runtime handles the tokenizer's
two error helpers if invoked. After the scanner declines the script
the final conversion copies the constructor's error. -/
def PushResponses (p : Permissions) (live protect : Word → Prop) (respond : State → Option State)
    (sp : Word) (m : Memory) (r : Nat → Word)
    (data cap : Word) (sig : List UInt8) : Prop :=
  ∀ vm s, ViaPushEntry p live respond sp vm m r data (word sig.length) cap s →
    Next.ErrorRuntime respond protect p.readable s
      (Next.frame (pushStack sp)) (r 27) ∧
    ∀ t, ViaPush p respond (pushStack sp) data sig s t → Declined live m sp r t →
      Runtime p respond live t

/-- One engine allocation, a false scanner result and the final
typed conversion return a nil engine and the non-push error. -/
def RejectedPush (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp : Word) (m : Memory) (r : Nat → Word)
    (data cap : Word) (sig : List UInt8) (verdict : Bool) : Prop :=
  ∃ vm s t u, ViaPushEntry p live respond sp vm m r data (word sig.length) cap s ∧
    ViaPush p respond (pushStack sp) data sig s t ∧ Declined live m sp r t ∧
    ViaPushBox p respond sp t u ∧ Returns p u (PushRejected live m r sp verdict)

variable {p : Permissions} {live protect : Word → Prop} {m : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp : Word}

/-- With active P2SH and a matching locking script, an unlocking
script that fails the push-only predicate leads to a checked
constructor error agreeing with the spend verdict. CLEANSTACK,
SIGPUSHONLY and the write barrier are off. -/
theorem returns_notPushOnly {flags : Script.Flags} {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (enabled : flags.p2sh = true) (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i tx.body.inputs.val.length
      input.scriptSig.code.val.length)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (active : ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ 0)
    (stack : r 2 = sp + 200) (even : r 1 &&& ~~~1 = r 1)
    (runtime : ObjectRuntime p live respond ⟨btcdRV64NewEngineBase, r, m⟩ sp (r 27)
      (btcdRV64NewEngineBase + 226) btcdRV64EngineTypeBase btcdRV64EngineType 440)
    (free : StackClear live sp)
    (image : ParserImage p live m sp (r 27)) (scan : PushImage p live m sp)
    (first : PushInput p live m sp (r 27) e.script e.cap input.scriptSig.code.val)
    (second : ParseInput p live m sp (r 27) (r 10) (r 12) coin.output.scriptPubKey.code.val)
    (size : r 11 = word coin.output.scriptPubKey.code.val.length)
    (hash : Script.isPayToScriptHash coin.output.scriptPubKey.code.val = true)
    (bad : Script.isPushOnly input.scriptSig.code.val = false)
    (err : PushErrorImage p live protect m sp e.script input.scriptSig.code.val.length)
    (responses : PushResponses p live protect respond sp m r e.script e.cap
      input.scriptSig.code.val) :
    RejectedPush p live respond sp m r e.script e.cap input.scriptSig.code.val
      (Script.scriptCheck flags coins i tx) := by
  rw [Spend.scriptCheck_notPushOnly ordered selected spent enabled hash bad]
  have nonempty : r 11 ≠ 0 := by
    simp only [Script.isPayToScriptHash, Bool.and_eq_true, beq_iff_eq] at hash
    rw [size, hash.1.1.1]
    decide
  have room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat := by
    have low := second.access.layout.read.1
    have high := env.read.1
    have guard := image.room
    have eq := congrArg BitVec.toNat (child_top sp)
    rw [BitVec.toNat_add] at eq ⊢
    change ((child sp).toNat + 224) % 2 ^ 64 = sp.toNat at eq
    change _ < (sp.toNat + 128) % 2 ^ 64
    omega
  obtain ⟨vm, _, path, ready⟩ :=
    prepareChecks env e (.inr nonempty) stack second.access.guard room runtime
  obtain ⟨s, select, call⟩ := ready.toPush env clean push active second size hash
  have entry : ViaPushEntry p live respond sp vm m r e.script
      (word input.scriptSig.code.val.length) e.cap s := ⟨path.append select, call⟩
  obtain ⟨helpers, box⟩ := responses vm s entry
  obtain ⟨t, scanPath, declined⟩ :=
    call.decline env image scan free second.access.layout.write first err bad helpers
  obtain ⟨u, final, ret⟩ := declined.reject env err stack even (box t scanPath declined)
  exact ⟨vm, s, t, u, entry, scanPath, declined, final, ret⟩

end BtcLean.Impl.ISA.RV64.NewEngine
