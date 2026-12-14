import BtcLean.Impl.ISA.RV64.ExecuteRipemdLoop

/-!
  # RV64 Hash160 invokes the linked RIPEMD-160 wrapper

  Checked claims:
  * The original frame addresses the SHA return area at SP +8.
  * The direct call passes the copied digest at SP +68 as a
    slice with length and capacity 32, and links back to +222.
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
  {sp src dst : Word} {n i : Nat}

private theorem pointers (mapped : Mapped btcdRV64Hash160Base btcdRV64Hash160 m)
    (ex : TextAccess p btcdRV64Hash160Base btcdRV64Hash160.size) :
    CheckedArrives p ⟨btcdRV64Hash160Base + 128, r, m⟩ (fun t =>
      t.pc = btcdRV64Hash160Base + 138 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 6 = r 2 + 8 + word 32 ∧ t.regs 7 = r 2 + 8 ∧ t.regs 10 = r 2 + 68 ∧
      t.mem = m) := by
  rv_block mapped 138
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem call (mapped : Mapped btcdRV64Hash160Base btcdRV64Hash160 m)
    (ex : TextAccess p btcdRV64Hash160Base btcdRV64Hash160.size) :
    CheckedArrives p ⟨btcdRV64Hash160Base + 210, r, m⟩ (fun t =>
      t.pc = btcdRV64Ripemd160Base ∧ t.regs 1 = btcdRV64Hash160Base + 222 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 2 + 68 ∧
      t.regs 11 = 32 ∧ t.regs 12 = 32 ∧ t.mem = m) := by
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The real post-SHA instructions copy all 32 result bytes into the
new slice and reach the RIPEMD-160 wrapper with the exact header. -/
theorem invokeRipemd (mapped : Mapped btcdRV64Hash160Base btcdRV64Hash160 m)
    (ex : TextAccess p btcdRV64Hash160Base btcdRV64Hash160.size)
    (safe : DisjointRead (r 2 + 68) 32 btcdRV64Hash160Base btcdRV64Hash160.size)
    (read : Span p.readable (r 2 + 8) 32) (write : Span p.writable (r 2 + 68) 32) :
    CheckedArrives p ⟨btcdRV64Hash160Base + 128, r, m⟩ (fun t =>
      t.pc = btcdRV64Ripemd160Base ∧ t.regs 1 = btcdRV64Hash160Base + 222 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 2 + 68 ∧
      t.regs 11 = 32 ∧ t.regs 12 = 32 ∧ Prefix m t.mem (r 2 + 8) (r 2 + 68) 32 32) := by
  obtain ⟨s, head, pc, top, thread, stop, src, dest, mem⟩ := pointers (r := r) mapped ex
  obtain ⟨u, trace, ready, stack, g, copied⟩ :=
    ripemdLoop (by rw [mem]; exact mapped) ex safe read write
      (DisjointRead.atOffsets (r 2) (by decide)) pc stop src dest
  rw [mem] at copied
  obtain ⟨t, last, reached, link, frame, tls, ptr, len, cap, same⟩ :=
    call (r := u.regs) (copied.1.mapped safe mapped) ex
  rw [← ready] at last
  rw [stack, top] at ptr
  exact ⟨t, head.trans (trace.trans last), reached, link, frame.trans (stack.trans top),
    tls.trans (g.trans thread), ptr, len, cap, same.symm ▸ copied⟩

end BtcLean.Impl.ISA.RV64.Execute
