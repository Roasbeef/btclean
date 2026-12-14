import BtcLean.Impl.ISA.RV64.ExecuteRipemdBytes

/-!
  # Three unrolled RV64 copies of the RIPEMD-160 digest

  The wrappers use the same signed byte loads and low byte stores
  as the SHA-256 copy loop. Only the source and destination registers
  change in the final group. Each proof decodes the corresponding
  interval of its own linked image.

  Checked claims:
  * Ripemd160 copies the twenty-byte result into the caller's frame.
  * Hash160 copies it into a local array and then to its own caller.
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

-- Split the repeated copy proof to keep elaboration memory bounded.
local macro "rv_copy_twenty " mapped:ident safe:ident rd:ident wr:ident
    gap:ident start:ident src:term:max dst:term:max : tactic =>
  `(tactic| (
    rv_block $mapped
    rw [← BitVec.add_zero $src, ← BitVec.add_zero $dst]
    apply transferByte $mapped $safe $rd $wr $gap $start (by decide) (by decide)
    intro mem image copied
    simp only [BitVec.add_zero]
    iterate 9
      rv_block image
      apply transferByte $mapped $safe $rd $wr $gap copied (by decide) (by decide)
      intro mem image copied
    as_aux_lemma =>
      iterate 10
        rv_block image
        apply transferByte $mapped $safe $rd $wr $gap copied (by decide) (by decide)
        intro mem image copied
      exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, copied⟩))

/-- The receiver's Sum buffer supplies every return byte of Ripemd160. -/
theorem ripemdCopy (mapped : Mapped btcdRV64Ripemd160Base btcdRV64Ripemd160 m)
    (ex : TextAccess p btcdRV64Ripemd160Base btcdRV64Ripemd160.size)
    (safe : DisjointRead (r 6) 20 btcdRV64Ripemd160Base btcdRV64Ripemd160.size)
    (read : Span p.readable (r 7) 20) (write : Span p.writable (r 6) 20)
    (gap : DisjointRead (r 6) 20 (r 7) 20) :
    CheckedArrives p ⟨btcdRV64Ripemd160Base + 354, r, m⟩ (fun t =>
      t.pc = btcdRV64Ripemd160Base + 514 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧ Prefix m t.mem (r 7) (r 6) 20 20) := by
  have initial : Prefix m m (r 7) (r 6) 20 0 := Core.Copy.start
  rv_copy_twenty mapped safe read write gap initial (r 7) (r 6)

/-- Hash160 copies the complete returned digest into its own frame. -/
theorem hashLocalCopy (mapped : Mapped btcdRV64Hash160Base btcdRV64Hash160 m)
    (ex : TextAccess p btcdRV64Hash160Base btcdRV64Hash160.size)
    (safe : DisjointRead (r 6) 20 btcdRV64Hash160Base btcdRV64Hash160.size)
    (read : Span p.readable (r 7) 20) (write : Span p.writable (r 6) 20)
    (gap : DisjointRead (r 6) 20 (r 7) 20) :
    CheckedArrives p ⟨btcdRV64Hash160Base + 230, r, m⟩ (fun t =>
      t.pc = btcdRV64Hash160Base + 390 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧ Prefix m t.mem (r 7) (r 6) 20 20) := by
  have initial : Prefix m m (r 7) (r 6) 20 0 := Core.Copy.start
  rv_copy_twenty mapped safe read write gap initial (r 7) (r 6)

/-- Hash160 copies the local digest to the opcode handler's return area. -/
theorem hashReturnCopy (mapped : Mapped btcdRV64Hash160Base btcdRV64Hash160 m)
    (ex : TextAccess p btcdRV64Hash160Base btcdRV64Hash160.size)
    (safe : DisjointRead (r 7) 20 btcdRV64Hash160Base btcdRV64Hash160.size)
    (read : Span p.readable (r 6) 20) (write : Span p.writable (r 7) 20)
    (gap : DisjointRead (r 7) 20 (r 6) 20) :
    CheckedArrives p ⟨btcdRV64Hash160Base + 394, r, m⟩ (fun t =>
      t.pc = btcdRV64Hash160Base + 554 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧ Prefix m t.mem (r 6) (r 7) 20 20) := by
  have initial : Prefix m m (r 6) (r 7) 20 0 := Core.Copy.start
  rv_copy_twenty mapped safe read write gap initial (r 6) (r 7)

end BtcLean.Impl.ISA.RV64.Execute
