import BtcLean.Impl.ISA.RV64.ExecuteWireLockReturn

/-!
  # The RV64 encoder invokes its deferred release

  Checked claims:
  * The body return pair and cleared flag occupy 17 consecutive bytes.
  * The closure pointer and linked method select the actual deferred function.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The encoder stores both error words and disarms the defer byte. -/
def deferSaved (m : Memory) (sp first second : Word) : Memory :=
  storeLE 1 (storeLE 8 (storeLE 8 m (sp + 72) first) (sp + 80) second) (sp + 71) 0

/-- The measured closure and method survive the two result words
and the flag store. The indirect call links back to +220. -/
theorem wireDeferCall
    (mapped : Mapped btcdRV64TxEncodeBase btcdRV64TxEncode m)
    (ex : TextAccess p btcdRV64TxEncodeBase btcdRV64TxEncode.size)
    (safe : DisjointRead sp 160 btcdRV64TxEncodeBase btcdRV64TxEncode.size)
    (write : Span p.writable sp 160) (read : Span p.readable sp 160)
    (aligned : sp.toNat % 8 = 0) (top : r 2 = sp)
    (closure : readLE m (sp + 152) 8 = sp + 88)
    (fn : readLE m (sp + 88) 8 = btcdRV64TxEncodeDeferBase) :
    CheckedArrives p ⟨btcdRV64TxEncodeBase + 202, r, m⟩ (fun t =>
      t.pc = btcdRV64TxEncodeDeferBase ∧ t.regs 1 = btcdRV64TxEncodeBase + 220 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 26 = sp + 88 ∧
      t.mem = deferSaved m sp (r 10) (r 11)) := by
  iterate 2
    rv_block mapped
    simp only [top, BitVec.reduceAdd, store64]
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
  rv_block mapped
  simp only [top, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have off := mapped.afterStore 1 0 (safe.storeField 71 1 (by decide))
  rv_block off
  simp (disch := decide) only [top, BitVec.reduceAdd, DisjointRead.read_field, closure, fn]
  exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide), _,
    .refl, rfl, rfl, top, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
