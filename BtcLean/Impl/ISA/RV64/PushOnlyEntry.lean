import BtcLean.Impl.ISA.RV64.ScanNextAccess
import BtcLean.Impl.ISA.PushOnlyImages

/-!
  # RV64 push-only scan entry

  The linked helper checks the goroutine stack guard and initializes
  a tokenizer on the stack from the incoming script slice.

  Checked claims:
  * The initial link and slice stores and tokenizer initialization
    have permission and reach the first loop header.
-/

namespace BtcLean.Impl.ISA.RV64.PushOnly

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.Scan (initMemory)

set_option maxRecDepth 32768

/-- The linked scanner can execute and the frame avoids its text.
The common Next permissions include the in-range opcode reads. -/
structure Access (p : Permissions) (sp g data : Word) (bytes : List UInt8) : Prop
    extends Scan.NextAccess p sp g data bytes where
  /-- The push-only code is executable. -/
  scan : TextAccess p btcdRV64PushOnlyBase btcdRV64PushOnly.size
  /-- The initialization writes miss the scanner. -/
  separate : DisjointRead sp 120 btcdRV64PushOnlyBase btcdRV64PushOnly.size

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp g data : Word} {bytes : List UInt8} {pos cap : Nat}

private theorem resume {addr : Word} {post : State → Prop}
    (mapped : Mapped btcdRV64PushOnlyBase btcdRV64PushOnly m)
    (safe : DisjointRead sp 120 btcdRV64PushOnlyBase btcdRV64PushOnly.size)
    (frame : Framed m heap sp 120)
    (run : Mapped btcdRV64PushOnlyBase btcdRV64PushOnly heap →
      Framed m heap sp 120 → CheckedArrives p ⟨addr, r, heap⟩ post) :
    CheckedArrives p ⟨addr, r, heap⟩ post :=
  run (frame.mapped safe mapped) frame

local macro "save " mapped:ident safe:ident write:ident aligned:ident : tactic =>
  `(tactic|
    (refine ⟨Spend.rvSlot $write $aligned (by decide) (by decide) (by decide), ?_⟩
     apply resume $mapped $safe
     · exact Framed.write (by decide) (by assumption)
     intro live written
     rv_block live 106))

/-- With sufficient stack the scanner reaches its first loop iteration
after saving the original link and initializing a fresh tokenizer. -/
theorem start (mapped : Mapped btcdRV64PushOnlyBase btcdRV64PushOnly m)
    (access : Access p sp (r 27) (r 10) bytes) (stack : r 2 + (-104) = sp)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat) :
    CheckedArrives p ⟨btcdRV64PushOnlyBase, r, m⟩ (fun t =>
      t.pc = btcdRV64PushOnlyBase + 106 ∧ t.regs 2 = sp ∧ t.regs 5 = sp + 16 ∧
      t.regs 27 = r 27 ∧ t.mem = initMemory sp r m) := by
  have ex := access.scan
  have safe := access.separate
  have write := access.write
  have aligned := access.aligned
  have link : DataAccess p.writable sp 8 := ⟨aligned, by simpa using write.field 0 8 (by decide)⟩
  rv_block mapped
  refine ⟨access.guard, ?_⟩
  rw [ite_eq_left (decide_eq_true room)]
  rv_block mapped
  rw [stack]
  refine ⟨link, ?_⟩
  have prior : Mapped btcdRV64PushOnlyBase btcdRV64PushOnly (store64 m sp (r 1)) :=
    mapped.afterStore 8 _ (fun i hi => le_trans (by decide : 8 ≤ 120) (safe i hi))
  rv_block prior
  rw [stack, store64_twice]
  refine ⟨link, ?_⟩
  have first : Framed m (store64 m sp (r 1)) sp 120 := by
    intro a n off
    exact (show DisjointRead sp 8 a n from fun i hi =>
      le_trans (by decide : 8 ≤ 120) (off i hi)).read_store _ _
  rv_block prior
  iterate 16
    simp (config := { failIfUnchanged := false }) only
      [BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, store64]
    save mapped safe write aligned
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.PushOnly
