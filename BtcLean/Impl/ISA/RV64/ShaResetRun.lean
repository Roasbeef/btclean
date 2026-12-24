import BtcLean.Impl.ISA.RV64.BlockWindow
import BtcLean.Impl.ISA.RV64.ExecuteSigningResetCall
import BtcLean.Impl.ISA.RV64.ExecuteSigningResetInitial
import BtcLean.Impl.ISA.RV64.GoSlot
import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.ShaStreamWrite

/-!
  # The Reset method of a new SHA-256 digest on RV64

  The btcd signature hashes reset a digest that they have just allocated. The
  method can return to any caller.

  Checked claims:
  * A zero digest becomes the digest of the empty message, and the method
    writes nothing else.
-/

namespace BtcLean.Impl.ISA.RV64.ShaReset

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {m : Memory} {r : Nat → Word} {d : Word} {s : State}

/-- The method clears both counters and returns through its link. -/
private theorem leave (mapped : Mapped btcdRV64ShaResetBase btcdRV64ShaReset m)
    (ex : TextAccess p btcdRV64ShaResetBase btcdRV64ShaReset.size) (receiver : r 10 = d)
    (write : Span p.writable d 120) (aligned : d.toNat % 8 = 0) (even : r 1 &&& ~~~1 = r 1) :
    CheckedArrives p ⟨btcdRV64ShaResetBase + 204, r, m⟩ fun t =>
      t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.mem = Execute.shaResetCounters m d := by
  have slot (off : Nat) (fits : off + 8 ≤ 120) (at_ : off % 8 = 0) :
      DataAccess p.writable (d + BitVec.ofNat 64 off) 8 := by
    refine ⟨?_, write.field off 8 fits⟩
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rv_window mapped ex
  rw [receiver]
  refine putCode mapped ex (slot 96 (by decide) rfl) fun mapped => ?_
  rv_window mapped ex
  rw [receiver]
  refine putCode mapped ex (slot 104 (by decide) rfl) fun mapped => ?_
  rv_window mapped ex
  exact ⟨even, trivial, trivial, rfl⟩

/-- The method resets a digest that is still zero. -/
theorem run (mapped : Mapped btcdRV64ShaResetBase btcdRV64ShaReset s.mem)
    (ex : TextAccess p btcdRV64ShaResetBase btcdRV64ShaReset.size)
    (pc : s.pc = btcdRV64ShaResetBase) (receiver : s.regs 10 = d) (read : Span p.readable d 120)
    (write : Span p.writable d 120) (aligned : d.toNat % 8 = 0)
    (even : s.regs 1 &&& ~~~1 = s.regs 1) (zero : ∀ j, j < 120 → s.mem (d + word j) = 0) :
    CheckedArrives p s fun t => t.pc = s.regs 1 ∧ t.regs 2 = s.regs 2 ∧ t.regs 27 = s.regs 27 ∧
      Changes [(d, 120)] s.mem t.mem ∧ ShaStream.At t.mem d [] := by
  have gap : DisjointRead d 120 btcdRV64ShaResetBase btcdRV64ShaReset.size := codeAway write ex.2
  have variant : readLE s.mem (s.regs 10 + 112) 1 = 0 := by
    have byte := zero 112 (by decide)
    simp only [word] at byte
    simp [receiver, readLE, byte]
  obtain ⟨x, first, xpc, x1, x2, x27, x10, xm⟩ := from_pc pc (Execute.reset256 (r := s.regs) mapped
    ex ⟨Nat.mod_one _, by rw [receiver]; exact read.field 112 1 (by decide)⟩ variant)
  obtain ⟨y, more, ypc, y1, y2, y27, y10, ym⟩ := from_pc xpc (Execute.resetStore (r := x.regs)
    (sp := d) (by rwa [xm]) ex gap write aligned (x10.trans receiver))
  have text : Mapped btcdRV64ShaResetBase btcdRV64ShaReset y.mem := by
    rw [ym, xm]
    exact (Changes.framed (Execute.resetWords_frame _ _) (List.mem_singleton_self _)).mapped
      (.single fun i hi => Nat.le_trans (by decide) (gap i hi)) mapped
  have link := y1.trans x1
  obtain ⟨z, last, zpc, z2, z27, zm⟩ := from_pc ypc (leave (r := y.regs) text ex y10 write aligned
    (by rw [link]; exact even))
  have done : z.mem = Execute.resetMemory s.mem d := by
    rw [zm, ym, xm]
    rfl
  refine ⟨z, (first.trans more).trans last, zpc.trans link, z2.trans (y2.trans x2),
    z27.trans (y27.trans x27), ?_, ?_⟩
  · rw [done]
    exact .framed (Execute.resetMemory_frame _ _) (List.mem_singleton_self _)
  rw [done]
  exact .of_initial (Execute.resetInitial zero)

end BtcLean.Impl.ISA.RV64.ShaReset
