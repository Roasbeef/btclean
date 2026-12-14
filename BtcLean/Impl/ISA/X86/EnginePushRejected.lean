import BtcLean.Impl.ISA.X86.EnginePushReject
import BtcLean.Impl.ISA.Spend.PushOnlyFailure

/-!
  # The x86-64 constructor rejects a non-push P2SH spend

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

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

/-- The first typed allocation and the subsequent constructor
instructions have reached the scanner entry. -/
def ViaPushEntry (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp fs vm : Word) (m : Memory) (r : Nat → Word) (f : Flags)
    (data len cap : Word) (s : State) : Prop :=
  ViaObject p live respond sp (r 14) fs (btcdAMD64NewEngineBase + 261)
    btcdAMD64EngineTypeBase btcdAMD64EngineType 440 vm ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ s ∧
  AtPush p live sp fs vm m r data len cap s

/-- At a reached scanner call, the runtime handles the tokenizer's
two error helpers if invoked. After the scanner declines the script
the final conversion copies the constructor's error. -/
def PushResponses (p : Permissions) (live protect : Word → Prop) (respond : State → Option State)
    (sp fs : Word) (m : Memory) (r : Nat → Word) (f : Flags)
    (data cap : Word) (sig : List UInt8) : Prop :=
  ∀ vm s, ViaPushEntry p live respond sp fs vm m r f data (word sig.length) cap s →
    Next.ErrorRuntime respond protect (Next.ErrorReadable p) s
      (Next.frame (Scan.frame sp - 8)) (Scan.frame sp - 8 - 8) (r 14) fs ∧
    ∀ t, ViaPush p respond (Scan.frame sp) data sig s t → Declined live m sp fs r t →
      Runtime p respond live t

/-- One engine allocation, a false scanner result and the final
typed conversion return a nil engine and the non-push error. -/
def RejectedPush (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp fs : Word) (m : Memory) (r : Nat → Word) (f : Flags)
    (data cap : Word) (sig : List UInt8) (verdict : Bool) : Prop :=
  ∃ vm s t u, ViaPushEntry p live respond sp fs vm m r f data (word sig.length) cap s ∧
    ViaPush p respond (Scan.frame sp) data sig s t ∧ Declined live m sp fs r t ∧
    ViaPushBox p respond sp t u ∧ Returns p u (PushRejected live m r sp fs verdict)

variable {p : Permissions} {live protect : Word → Prop} {m : Memory} {r : Nat → Word}
  {respond : State → Option State} {sp fs : Word} {f : Flags}

/-- With active P2SH and a matching locking script, an unlocking
script that fails the push-only predicate leads to a checked
constructor error agreeing with the spend verdict. CLEANSTACK,
SIGPUSHONLY and the write barrier are off. -/
theorem returns_notPushOnly {flags : Script.Flags} {coins : List Coin} {i : Nat}
    {tx : Tx} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (enabled : flags.p2sh = true) (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i tx.body.inputs.val.length
      input.scriptSig.code.val.length)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false)
    (active : (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = true)
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (runtime : ObjectRuntime p live respond ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ sp (r 14) fs
      (btcdAMD64NewEngineBase + 261) btcdAMD64EngineTypeBase btcdAMD64EngineType 440)
    (free : StackClearAt true live sp)
    (image : ParserImage p live m sp (r 14)) (scan : PushImage p live m sp)
    (first : PushInput p live m sp (r 14) e.script e.cap input.scriptSig.code.val)
    (second : ParseInput p live m sp (r 14) (r 0) (r 1) coin.output.scriptPubKey.code.val)
    (size : r 3 = word coin.output.scriptPubKey.code.val.length)
    (hash : Script.isPayToScriptHash coin.output.scriptPubKey.code.val = true)
    (bad : Script.isPushOnly input.scriptSig.code.val = false)
    (err : PushErrorImage p live protect m sp)
    (responses : PushResponses p live protect respond sp fs m r f e.script e.cap
      input.scriptSig.code.val) :
    RejectedPush p live respond sp fs m r f e.script e.cap input.scriptSig.code.val
      (Script.scriptCheck flags coins i tx) := by
  rw [Spend.scriptCheck_notPushOnly ordered selected spent enabled hash bad]
  have nonempty : r 3 ≠ 0 := by
    simp only [Script.isPayToScriptHash, Bool.and_eq_true, beq_iff_eq] at hash
    rw [size, hash.1.1.1]
    decide
  have room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat := by
    have low := first.access.read.1
    rw [pushBottom] at low
    have high := env.read.1
    have guard := image.room
    have eq := congrArg BitVec.toNat (child_top sp)
    rw [BitVec.toNat_add] at eq ⊢
    change ((child sp).toNat + 232) % 2 ^ 64 = sp.toNat at eq
    change _ < (sp.toNat + 136) % 2 ^ 64
    omega
  obtain ⟨vm, start, path, ready⟩ :=
    prepareChecks env e (.inr nonempty) stack lo hi first.access.guard room runtime
  obtain ⟨_, s, select, call⟩ := ready.toPush env clean push active second size hash
  have entry : ViaPushEntry p live respond sp fs vm m r f e.script
      (word input.scriptSig.code.val.length) e.cap s := ⟨path.append select, call⟩
  obtain ⟨helpers, box⟩ := responses vm s entry
  obtain ⟨t, scanPath, declined⟩ := call.decline env image scan free first err bad helpers
  obtain ⟨u, final, ret⟩ := declined.reject env err stack canonical (box t scanPath declined)
  exact ⟨vm, s, t, u, entry, scanPath, declined, final, ret⟩

end BtcLean.Impl.ISA.X86.NewEngine
