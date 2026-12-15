import BtcLean.Impl.ISA.RV64.ExecuteFindRoom

/-!
  # Saving the output header in RV64 findAndDelete

  Checked claims:
  * The three stores supply the next test's saved header.
  * The linked memmove call targets the exact output suffix.
  * The reloads use the saved bit, script length and pattern width.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

variable {n : Nat} {bytes : List UInt8}

variable {idx : Nat} {flag ptr : Word}

variable {cut len : Nat}

/-- The three saved words describe the prefix after the pending append. -/
def findAppend (m : Memory) (sp ptr : Word) (n : Nat) : Memory :=
  let m := storeLE 8 m (sp + 64) 25
  let m := storeLE 8 m (sp + 104) ptr
  storeLE 8 m (sp + 56) (word n)

/-- The routine saves the output header and calls the copy trampoline
with the measured cursor gap and first free destination byte. -/
theorem findEmit (mapped : Mapped btcdRV64FindAndDeleteBase btcdRV64FindAndDelete m)
    (ex : TextAccess p btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (safe : DisjointRead sp 120 btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (write : Span p.writable sp 120) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (room : r 7 = 25) (lenAt : r 8 = word len)
    (pointer : r 10 = ptr) (total : r 16 = word n) :
    CheckedArrives p ⟨btcdRV64FindAndDeleteBase + 196, r, m⟩ (fun t =>
      t.pc = btcdRV64MemmoveTrampolineBase ∧ t.regs 1 = btcdRV64FindAndDeleteBase + 212 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = ptr + word len ∧
      t.regs 11 = r 6 ∧ t.regs 12 = r 13 ∧ t.mem = findAppend m sp ptr n) := by
  iterate 3
    rv_block mapped
    simp only [stack, store64]
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
  rv_block mapped
  rw [pointer, room, lenAt, total]
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl⟩

/-- The copy return resumes the length test with the saved cursor,
deletion bit, pattern width and script length. -/
theorem findEmitted (mapped : Mapped btcdRV64FindAndDeleteBase btcdRV64FindAndDelete m)
    (ex : TextAccess p btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (read : Span p.readable sp 168) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (width : readLE m (sp + 160) 8 = word n) (size : readLE m (sp + 136) 8 = 25)
    (cursor : readLE m (sp + 80) 8 = word idx) (bit : readLE m (sp + 55) 1 = flag) :
    CheckedArrives p ⟨btcdRV64FindAndDeleteBase + 212, r, m⟩ (fun t =>
      t.pc = btcdRV64FindAndDeleteBase + 230 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = word n ∧ t.regs 6 = 25 ∧ t.regs 7 = word idx ∧ t.regs 8 = flag ∧
      t.mem = m) := by
  rv_block mapped
  rw [stack, width, size, cursor, bit]
  exact ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    _, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
