import BtcLean.Impl.ISA.RV64.ExecuteHashSaved

/-!
  # The RV64 caller enters scriptcrypto.Hash160

  After the allocation returns, the caller records the digest
  buffer and reloads the three words saved by the pop path.

  Checked claims:
  * The checked call gives Hash160 the data pointer, size and capacity.
  * The allocated pointer is saved in the handler's frame at +104.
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


/-- The handler's storage of the allocation result leaves an
independent eight-byte slot below the dispatcher's stack. -/
def hashBuffer (m : Memory) (sp ptr : Word) : Memory :=
  storeLE 8 m (sp + 240) ptr

/-- The caller saves the allocated object and passes the original
popped slice to the linked scriptcrypto.Hash160 routine. -/
theorem hashInvoke (mapped : Mapped btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160 m)
    (ex : TextAccess p btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size)
    (safe : DisjointRead sp 296 btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size)
    (read : Span p.readable sp 296) (write : Span p.writable sp 296)
    (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp + 136)
    (pointer : readLE m (sp + 232) 8 = value)
    (length : readLE m (sp + 216) 8 = len)
    (room : readLE m (sp + 224) 8 = cap) :
    CheckedArrives p ⟨btcdRV64OpcodeHash160Base + 82, r, m⟩ (fun t =>
      t.pc = btcdRV64Hash160Base ∧ t.regs 1 = btcdRV64OpcodeHash160Base + 94 ∧
      t.regs 2 = sp + 136 ∧ t.regs 27 = r 27 ∧ t.regs 10 = value ∧ t.regs 11 = len ∧
      t.regs 12 = cap ∧ t.mem = hashBuffer m sp (r 10)) := by
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 10) (safe.storeField 240 8 (by decide))
  rv_block saved
  simp (disch := decide) only [stack, BitVec.add_assoc, BitVec.reduceAdd, DisjointRead.read_field]
  iterate 3 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, rfl, stack, rfl, pointer, length, room, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
