import BtcLean.Impl.ISA.RV64.VerifyCountFinish

/-!
  # First nonempty script at either base interpreter call

  The script object, execution record and number of zero fills
  depend on which argument contains the first nonempty script.

  Checked claims:
  * A nonempty unlocking script runs at the first interpreter
    call. After an empty unlocking script the locking script
    runs at the second call.
  * Either call starts with both stacks empty and the saved
    registers and status pointer intact.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {bias sp guard fn canary object : Word} {fills : List Word}
  {response : State → Option State}

/-- The first nonempty script occupies the unlocking object or
the locking object following a represented empty unlocking script.
The resolved zero fills identify the corresponding call. -/
def FirstAt (p : Permissions) (m : Memory) (r : Nat → Word) (sp : Word) (input : TxIn)
    (coin : Coin) (op : UInt8) (tail : List UInt8) (object : Word) (fills : List Word) : Prop :=
  (input.scriptSig.code.val = op :: tail ∧ object = r 10 ∧ fills = [sp + 217, sp + 258]) ∨
  (input.scriptSig.code.val = [] ∧ coin.output.scriptPubKey.code.val = op :: tail ∧
    EmptyScript p m sp (r 15) (r 10) ∧ object = r 11 ∧
    fills = [sp + 217, sp + 258, sp + 345, sp + 386])

/-- The first nonempty script runs at the call selected by its
position, with intact headers and the correct execution record. -/
theorem reachFirst {op : UInt8} {tail : List UInt8} {input : TxIn} {coin : Coin}
    (place : FirstAt p m r sp input coin op tail object fills)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (off : r 13 &&& 32 = 0) :
    ∃ s, Memset.Via p fn response fills ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      ∃ pc record, EvalCall (bias + coreRV64VerifyScriptBase) sp guard r pc object record s ∧
        (pc = 224 ∨ pc = 328) ∧ Fields sp (r 15) s.regs ∧ Intact r sp canary m s.mem := by
  rcases place with ⟨_, rfl, rfl⟩ | ⟨_, _, empty, rfl, rfl⟩
  · obtain ⟨s, path, call, intact⟩ := reachSig loaded frames env runtime ready stack off
    have ⟨_, _, _, _, _, _, _, field, status, _⟩ := call
    exact ⟨s, path, _, _, call, .inl rfl, ⟨.inl field, status⟩, intact⟩
  obtain ⟨s, path, call, _, _, intact⟩ := reachPk loaded frames env runtime ready stack off empty
  have ⟨_, _, _, _, _, _, _, field, status, _⟩ := call
  exact ⟨s, path, _, _, call, .inr rfl, ⟨.inr field, status⟩, intact⟩

end BtcLean.Impl.ISA.RV64.Verify
