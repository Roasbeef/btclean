import SailExecuteKeyLiteralPath

/-!
  # Reading the two RV64 comparison operands at handler entry

  Read both pointers and lengths from the current stack rather
  than taking the operands from the fixture. The inline commitment
  has two further script bytes in its backing capacity.

  Checked claims:
  * The actual upper slots are the key digest and the locking
    commitment at the reached handler, even if they differ.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Execute (base)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {t v : State} {tx : Tx}
  {input : TxIn}

/-- The measured stack supplies two 20-byte operands. Its engine
retains the original position and transaction. -/
def LiteralView (v : State) (body : TxBody) (i : Nat) (digest commitment : List UInt8) : Prop :=
  let base := readLE v.mem (EngineWitness.window 0 + 288) 8
  let left := StackPush.slot base 2
  let right := StackPush.slot base 3
  v.pc = btcdRV64OpcodeEqualVerifyBase ∧ v.regs 1 = btcdRV64DispatchOpcodeBase + 1632 ∧
  readLE v.mem (EngineWitness.window 0 + 296) 8 = 4 ∧
  readLE v.mem (EngineWitness.window 0 + 376) 8 = 3 ∧
  readLE v.mem (left + 8) 8 = 20 ∧ readLE v.mem (left + 16) 8 = 20 ∧
  readLE v.mem (right + 8) 8 = 20 ∧ readLE v.mem (right + 16) 8 = 22 ∧
  ShaReply.argument v.mem (readLE v.mem left 8) (readLE v.mem (left + 8) 8) = digest ∧
  ShaReply.argument v.mem (readLE v.mem right 8) (readLE v.mem (right + 8) 8) = commitment ∧
  Spend.TxFixture.BodyAt v.mem (EngineWitness.window 0 + 8) i body

/-- The two measured slots at the charged handler recover the hash
of the second pushed item and the selected coin's commitment. -/
theorem LiteralPath.reads (path : LiteralPath tx i input h signature key t v)
    (size : h.length = 20) : LiteralView v tx.body i (Hash160.hash160 key.data) h := by
  obtain ⟨_, _, _, _, _, _, _, _, _, reached⟩ := path.call
  obtain ⟨entered, pc, link, charged, ⟨items, slot, payload, _⟩, _⟩ := reached
  obtain ⟨_, _, _, _, _, _, _, _, _, _, handler⟩ := entered
  obtain ⟨array, count, _⟩ := handler.2.2.header
  obtain ⟨ptr, len, cap⟩ := items.third
  obtain ⟨src, length, room⟩ := slot
  change readLE v.mem (EngineWitness.window 0 + 288) 8 = EngineWitness.window 2 at array
  change readLE v.mem (StackPush.slot (EngineWitness.window 2) 2) 8 =
    EngineWitness.window 4 at ptr
  change readLE v.mem (StackPush.slot (EngineWitness.window 2) 3) 8 = 0x9003 at src
  unfold LiteralView
  intro base left right
  dsimp only [left, right, base]
  rw [array]
  refine ⟨pc, link, count, charged, len, cap, length, room, ?_, ?_, path.body⟩
  · rw [ptr]
    exact ShaReply.reads (by rw [len, Hash160.hash160_length]; rfl)
      (by rw [Hash160.hash160_length]; decide) items.digest
  rw [src]
  exact ShaReply.reads (by rw [length, size]; rfl) (by rw [size]; decide) payload

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.LiteralPath.reads

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
