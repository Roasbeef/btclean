import BtcLean.Impl.ISA.RV64.VerifyCopyNullDispatch
import BtcLean.Impl.ISA.RV64.VerifyCopyNullPayload

/-!
  # One checked iteration for a null RV64 backup item

  Checked claims:
  * Both cursors advance and the saved vector has three null pointers.
  * No call occurs and every read outside the destination slot is unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory} {base sp guard : Word}

/-- The verifier publishes an empty vector and advances to the next
element or the installation block, using only checked instructions. -/
theorem copyNullElement
    (mapped : Text.Mapped base verdictCode m)
    (safe : DisjointRead (regs 21) 24 base verdictCode.size)
    (read : Span p.readable (regs 22) 24) (src : (regs 22).toNat % 8 = 0)
    (write : Span p.writable (regs 21) 24) (aligned : (regs 21).toNat % 8 = 0)
    (live : Live r sp guard regs)
    (source : DisjointRead (regs 21) 24 (regs 22) 24)
    (first : readLE m (regs 22) 8 = 0)
    (last : readLE m (regs 22 + 8) 8 = 0)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 834, regs, m⟩ (fun t =>
      t.pc = (if regs 27 = regs 22 + 24 then base + 956 else base + 834) ∧
      Live r sp guard t.regs ∧ t.regs 18 = regs 18 ∧ t.regs 26 = regs 26 ∧
      t.regs 27 = regs 27 ∧ t.regs 21 = regs 21 + 24 ∧ t.regs 22 = regs 22 + 24 ∧
      Output.Header t.mem (regs 21) 0 0 0 ∧ Framed m t.mem (regs 21) 24) := by
  obtain ⟨u, firstRun, site, held, nilPtr, len, keep, clear⟩ :=
    copyNullPayload mapped safe read src write aligned live first last ex
  have dst := keep 21 (by decide)
  have cur := keep 22 (by decide)
  have hd : DisjointRead (regs 21) 24 (regs 22) 8 := by
    simpa using source.field 0 8 (by decide)
  have tl : DisjointRead (regs 21) 24 (regs 22 + 8) 8 := source.field 8 8 (by decide)
  have image := clear.mapped safe mapped
  obtain ⟨v, readRun, ready, args, zero, length, same, head, prepare⟩ :=
    dispatchNull image (dst.symm ▸ safe) (cur.symm ▸ read) (cur.symm ▸ src)
      (dst.symm ▸ write) (dst.symm ▸ aligned) held (by rw [dst, cur]; exact source)
      nilPtr len (by rw [cur]; exact (clear _ _ hd).trans first)
      (by rw [cur]; exact (clear _ _ tl).trans last) ex
  rw [← site] at readRun
  rw [dst] at head prepare
  have next := (same 21 (by decide)).trans dst
  have after := (same 22 (by decide)).trans cur
  have limit := (same 27 (by decide)).trans (keep 27 (by decide))
  obtain ⟨t, path, stop, mem, liveArgs, key, main, endReg, dest, slot⟩ :=
    advanceCopy (prepare.mapped safe image) (next.symm ▸ safe) (next.symm ▸ write)
      (next.symm ▸ aligned) args ex
  rw [← ready] at path
  rw [limit, after] at stop
  rw [next, zero, length] at mem
  change t.mem = store64 v.mem (regs 21 + 8) 0 at mem
  rw [next] at dest
  rw [after] at slot
  refine ⟨t, firstRun.trans (readRun.trans path), stop, liveArgs,
    key.trans ((same 18 (by decide)).trans (keep 18 (by decide))),
    main.trans ((same 26 (by decide)).trans (keep 26 (by decide))),
    endReg.trans limit, dest, slot, ?_, ?_⟩
  · rw [mem]
    refine ⟨?_, Scan.read_eight .., ?_⟩
    · conv_lhs => arg 2; rw [← BitVec.add_zero (regs 21)]
      rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide), BitVec.add_zero]
      exact head.1
    · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
      exact head.2.2
  rw [mem]
  exact Framed.write (by decide)
    (fun a k apart => (prepare a k apart).trans (clear a k apart))

end BtcLean.Impl.ISA.RV64.Verify
