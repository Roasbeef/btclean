import SailExecuteKeyCheckPath

/-!
  # The actual two CHECKSIG operands

  Read the caller stack through its current base pointer. Each
  item supplies both its actual stored length and its payload.

  Checked claims:
  * At handler entry the two operands are the original signature
    and public key, in that order.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old live permissions)
open Spend (PushSequence)
open Execute (PushItem)

set_option maxRecDepth 65536

variable {m : Memory} {i : Nat} {h : List UInt8} {signature key : Script.Token}
  {tx : Tx} {input : TxIn} {a : State} {result : State} {heap : Memory}

/-- Read the payload of a stack item through its stored pointer
and length. -/
def stackItem (m : Memory) (slot : Word) : List UInt8 :=
  ShaReply.argument m (readLE m (slot + 0) 8) (readLE m (slot + 8) 8)

/-- A measured push supplies its exact payload as the stored slice. -/
theorem stackItem_eq {ptr data : Word} {d pos cap : Nat} {token : Script.Token}
    (item : PushItem permissions live m old ptr data d pos cap token heap)
    (size : token.data.length ≤ 520) :
    stackItem heap (StackPush.slot ptr d) = token.data := by
  rw [stackItem, item.1.1, item.1.2.1]
  exact ShaReply.reads rfl (by omega) item.2.1

/-- The original transaction and the two operands at the charged
CHECKSIG handler, measured through the engine's own stack. -/
def CheckView (a : State) (body : TxBody) (i : Nat) (signature key : Script.Token) : Prop :=
  let base := readLE a.mem (EngineWitness.window 0 + 288) 8
  a.pc = btcdRV64OpcodeCheckSigBase ∧ a.regs 1 = btcdRV64DispatchOpcodeBase + 2760 ∧
  readLE a.mem (EngineWitness.window 0 + 296) 8 = 2 ∧
  readLE a.mem (EngineWitness.window 0 + 376) 8 = 4 ∧
  stackItem a.mem (StackPush.slot base 0) = signature.data ∧
  stackItem a.mem (StackPush.slot base 1) = key.data ∧
  Spend.TxFixture.BodyAt a.mem (EngineWitness.window 0 + 8) i body

/-- The measured first and second slices are the same signature
and key supplied by the selected input. -/
theorem CheckPath.reads (path : CheckPath tx i input h signature key result a)
    (unlock : PushSequence input.scriptSig.code.val [signature, key]) :
    CheckView a tx.body i signature key := by
  obtain ⟨_, _, _, _, _, _, _, pc, link, charged, _⟩ := path.call
  obtain ⟨array, count, _⟩ := path.caller.main
  change readLE a.mem (EngineWitness.window 0 + 288) 8 = EngineWitness.window 2 at array
  unfold CheckView
  intro base
  dsimp only [base]
  rw [array]
  exact ⟨pc, link, count, charged,
    stackItem_eq path.caller.first (unlock.bounds signature (by simp)).2,
    stackItem_eq path.caller.second (unlock.bounds key (by simp)).2, path.caller.body⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.stackItem_eq
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.CheckPath.reads

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
