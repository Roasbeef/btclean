import BtcLean.Impl.ISA.RV64.ExecuteFindDone

/-!
  # RV64 findAndDelete publication and both returns

  Checked claims:
  * The final copy request carries a zero count and the first free
    destination pointer.
  * Both return blocks reload the selected slice and saved link.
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

/-- The final three stores spill the output header around the empty copy. -/
def findFinal (m : Memory) (sp ptr : Word) (len : Nat) : Memory :=
  let m := storeLE 8 m (sp + 112) ptr
  let m := storeLE 8 m (sp + 96) 25
  storeLE 8 m (sp + 88) (word len)

/-- The empty final copy takes the checked +428 return link after
storing the updated output header. -/
theorem findPublish (mapped : Mapped btcdRV64FindAndDeleteBase btcdRV64FindAndDelete m)
    (ex : TextAccess p btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (safe : DisjointRead sp 120 btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (write : Span p.writable sp 120) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (len : r 5 = word n) (size : r 6 = word n) (cap : r 7 = 25)
    (buffer : r 10 = ptr) (source : r 11 = 0x9000) (empty : r 13 = 0) :
    CheckedArrives p ⟨btcdRV64FindAndDeleteBase + 414, r, m⟩ (fun t =>
      t.pc = btcdRV64MemmoveTrampolineBase ∧ t.regs 1 = btcdRV64FindAndDeleteBase + 428 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = ptr + word n ∧ t.regs 11 = 0x9000 ∧
      t.regs 12 = 0 ∧ t.mem = findFinal m sp ptr n) := by
  iterate 3
    rv_block mapped
    simp only [stack, store64]
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
  rv_block mapped
  rw [buffer, cap, size, len]
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, source, empty, rfl⟩

/-- Either final RET reaches removeSignature at +84 with the
reloaded three-word slice and the caller's original stack. -/
theorem findReturn {changed : Bool}
    (mapped : Mapped btcdRV64FindAndDeleteBase btcdRV64FindAndDelete m)
    (ex : TextAccess p btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (read : Span p.readable sp 168) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (saved : readLE m sp 8 = btcdRV64RemoveSignatureBase + 84)
    (head : readLE m (sp + if changed then 112 else 128) 8 = ptr)
    (len : readLE m (sp + if changed then 88 else 136) 8 = word n)
    (cap : readLE m (sp + if changed then 96 else 144) 8 = 25) :
    RunToRet (some p)
      ⟨btcdRV64FindAndDeleteBase + (if changed then 428 else 444), r, m⟩ (fun t =>
      t.pc = btcdRV64RemoveSignatureBase + 84 ∧ t.mem = m ∧
      t.regs 2 = sp + 120 ∧ t.regs 27 = r 27 ∧ t.regs 10 = ptr ∧
      t.regs 11 = word n ∧ t.regs 12 = 25) := by
  have access : Need (some p) (fun p => TextAccess p btcdRV64FindAndDeleteBase
      btcdRV64FindAndDelete.size) := Need.some.mpr ex
  cases changed <;> simp only [Bool.false_eq_true, ↓reduceIte] at head len cap ⊢
  all_goals
    rv_block mapped
    rw [stack, saved, head, len, cap]
    iterate 3 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
    refine ⟨?_, by decide, ?_⟩
    · simpa using Spend.rvSlot (off := 0) (n := 8) read aligned (by decide) (by decide)
        (by decide)
    · simp

end BtcLean.Impl.ISA.RV64.Execute
