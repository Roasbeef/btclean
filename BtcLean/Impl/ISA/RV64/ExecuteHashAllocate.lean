import BtcLean.Impl.ISA.RV64.ExecuteHashEnter

/-!
  # The first RV64 OP_HASH160 allocation request

  A successful nipN returns its slice in x10, x11 and x12.
  The caller records that slice and loads the type address
  via AUIPC and ADDI before following the linked trampoline.

  Checked claims:
  * The nil error takes the branch to runtime.newobject.
  * The actual argument is 0x4a8940. No descriptor contents
    or runtime response are assumed.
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


/-- The saved slice places length and capacity before the data pointer. -/
def hashArgs (m : Memory) (sp value len cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 224) cap) (sp + 216) len) (sp + 232) value

/-- A nil error after nipN reaches runtime.newobject with the linked return address
and type argument, after saving the actual payload pointer, length and capacity. -/
theorem hashAllocate (mapped : Mapped btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160 m)
    (ex : TextAccess p btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size)
    (safe : DisjointRead sp 296 btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size)
    (jump : Mapped btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline m)
    (jumpEx : TextAccess p btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline.size)
    (jumpSafe : DisjointRead sp 296 btcdRV64NewObjectTrampolineBase
      btcdRV64NewObjectTrampoline.size)
    (write : Span p.writable sp 296) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 136) (nil : r 13 = 0) :
    CheckedArrives p ⟨btcdRV64OpcodeHash160Base + 60, r, m⟩ (fun t =>
      t.pc = btcdRV64NewObjectBase ∧ t.regs 1 = btcdRV64OpcodeHash160Base + 82 ∧
      t.regs 2 = sp + 136 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0x4a8940 ∧
      t.mem = hashArgs m sp (r 10) (r 11) (r 12)) := by
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have a := mapped.afterStore 8 (r 12) (safe.storeField 224 8 (by decide))
  rv_block a
  simp only [stack, BitVec.add_assoc, BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have b := a.afterStore 8 (r 11) (safe.storeField 216 8 (by decide))
  rv_block b
  simp only [stack, BitVec.add_assoc, BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have c := b.afterStore 8 (r 10) (safe.storeField 232 8 (by decide))
  rv_block c
  have ja := jump.afterStore 8 (r 12) (jumpSafe.storeField 224 8 (by decide))
  have jb := ja.afterStore 8 (r 11) (jumpSafe.storeField 216 8 (by decide))
  have jc := jb.afterStore 8 (r 10) (jumpSafe.storeField 232 8 (by decide))
  change CheckedArrives p ⟨btcdRV64NewObjectTrampolineBase, _, _⟩ _
  rv_block jc
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
