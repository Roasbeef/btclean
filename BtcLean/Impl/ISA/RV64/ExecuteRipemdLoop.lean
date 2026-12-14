import BtcLean.Impl.ISA.RV64.ExecuteRipemdBlock

/-!
  # The linked RV64 digest copy loop

  Each iteration transfers eight bytes using checked byte loads
  and stores. The two advancing registers and the fixed limit give
  exactly four passes before the RIPEMD-160 call.

  Checked claims:
  * The loop exits precisely after four groups of eight bytes.
  * Every destination byte equals its original SHA-256 byte.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.Core.Copy (Prefix)

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp src dst g : Word} {n i : Nat}

/-- The copy's actual branch target, registers and transferred prefix. -/
def CopyPoint (m : Memory) (sp g src dst : Word) (i : Nat) (s : State) : Prop :=
  s.pc = (if i < 4 then btcdRV64Hash160Base + 138 else btcdRV64Hash160Base + 210) ∧
  s.regs 2 = sp ∧ s.regs 27 = g ∧ s.regs 6 = src + word 32 ∧
  s.regs 7 = src + word (8 * i) ∧ s.regs 10 = dst + word (8 * i) ∧
  Prefix m s.mem src dst 32 (8 * i)

/-- The checked eight-byte body and cursor test advance a digest prefix
by one group without assuming the result of the test. -/
theorem CopyPoint.advance {s : State}
    (point : CopyPoint m sp g src dst i s) (below : i < 4)
    (mapped : Mapped btcdRV64Hash160Base btcdRV64Hash160 m)
    (ex : TextAccess p btcdRV64Hash160Base btcdRV64Hash160.size)
    (safe : DisjointRead dst 32 btcdRV64Hash160Base btcdRV64Hash160.size)
    (read : Span p.readable src 32) (write : Span p.writable dst 32)
    (gap : DisjointRead dst 32 src 32) :
    CheckedArrives p s (CopyPoint m sp g src dst (i + 1)) := by
  obtain ⟨pc, top, thread, endAt, ptr, dest, prior⟩ := point
  rw [ite_eq_left below] at pc
  have fit : 8 * i + 8 ≤ 32 := by omega
  have text := prior.1.mapped safe mapped
  obtain ⟨v, trace, next, vs, vg, ve, vp, vd, copied⟩ :=
    ripemdEight (r := s.regs) text ex
      (by rw [dest]; exact safe.storeField (8 * i) 8 fit)
      (by rw [ptr]; exact read.field (8 * i) 8 fit)
      (by rw [dest]; exact write.field (8 * i) 8 fit)
      (by rw [ptr, dest]; exact (gap.storeField (8 * i) 8 fit).field (8 * i) 8 fit)
  rw [← pc] at trace
  rw [ptr, dest] at copied
  have progress := appendEight prior fit gap copied
  obtain ⟨t, update, after, a, b, c, d, e, mem⟩ :=
    ripemdNext (r := v.regs) (progress.1.mapped safe mapped) ex below
      (ve.trans endAt) (vp.trans ptr) (vd.trans dest)
  rw [← next] at update
  refine ⟨t, trace.trans update, after, a.trans (vs.trans top), b.trans (vg.trans thread),
    c.trans (ve.trans endAt), d, e, ?_⟩
  rw [mem, Nat.mul_succ]
  exact progress

/-- A complete copy reaches the following call setup and changes only
the 32 destination bytes, leaving all disjoint reads untouched. -/
theorem ripemdLoop {s : State}
    (mapped : Mapped btcdRV64Hash160Base btcdRV64Hash160 s.mem)
    (ex : TextAccess p btcdRV64Hash160Base btcdRV64Hash160.size)
    (safe : DisjointRead dst 32 btcdRV64Hash160Base btcdRV64Hash160.size)
    (read : Span p.readable src 32) (write : Span p.writable dst 32)
    (gap : DisjointRead dst 32 src 32)
    (pc : s.pc = btcdRV64Hash160Base + 138) (stop : s.regs 6 = src + word 32)
    (ptr : s.regs 7 = src) (dest : s.regs 10 = dst) :
    CheckedArrives p s (fun t => t.pc = btcdRV64Hash160Base + 210 ∧
      t.regs 2 = s.regs 2 ∧ t.regs 27 = s.regs 27 ∧ Prefix s.mem t.mem src dst 32 32) := by
  have initial : CopyPoint s.mem (s.regs 2) (s.regs 27) src dst 0 s := by
    refine ⟨pc, rfl, rfl, stop, ?_, ?_, Core.Copy.start⟩ <;> simp [word, ptr, dest]
  obtain ⟨t, trace, after, top, thread, _, _, _, copied⟩ :=
    Core.Copy.run (n := 4) (rel := CheckedStep p) _ s initial
      (fun _ hi _ state => state.advance hi mapped ex safe read write gap)
  exact ⟨t, trace, after, top, thread, copied⟩

end BtcLean.Impl.ISA.RV64.Execute
