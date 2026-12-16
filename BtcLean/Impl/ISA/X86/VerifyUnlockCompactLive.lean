import BtcLean.Impl.ISA.X86.VerifyUnlockCompactStart

/-!
  # CompactSize state after the width test

  The three paths share the saved values and their SHA prefix. The
  actual branch determines whether the first byte is the count, FD or FE.

  Checked claims:
  * The checked helper reaches its selected arm with the original count,
    receiver, guard, saved words and SHA state intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Compact
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {nested : Bool}

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {n : Nat} {bytes data : List UInt8} {start s w next : State} {scratch : Memory}

/-- A live CompactSize frame between complete writer calls. -/
structure CompactLive (start s : State) (n : Nat) (bytes : List UInt8)
    (nested : Bool := false) : Prop where
  /-- The helper uses the same stack base between calls. -/
  top : s.regs 4 = countBase nested
  /-- RBX and RBP retain the count and receiver across both writes. -/
  args : s.regs 3 = word n ∧ s.regs 5 = writerContext
  /-- The other four nonvolatile general registers retain their values. -/
  kept : s.regs 12 = start.regs 12 ∧ s.regs 13 = start.regs 13 ∧
    s.regs 14 = start.regs 14 ∧ s.regs 15 = start.regs 15
  /-- The thread still points to the same guard and clears DF. -/
  thread : s.fsBase = 0x6000 ∧ s.directionFlag = false
  /-- Both spilled registers and the saved guard remain available. -/
  slots : readLE s.mem (countBase nested + 40) 8 = start.regs 3 ∧
    readLE s.mem (countBase nested + 48) 8 = start.regs 5 ∧
    readLE s.mem (countBase nested + 24) 8 = readLE start.mem (start.fsBase + 40) 8
  /-- All changes stay inside the helper and its SHA receiver. -/
  frame : CompactFrame start.mem s.mem nested
  /-- The actual HashWriter state records this prefix. -/
  data : Core.Sha.Buffered s.mem writerContext bytes

/-- The helper follows its real width test to the one-byte, FD or FE arm,
with all the registers and storage needed for subsequent calls. -/
theorem CompactEntry.begin (h : CompactEntry start n bytes nested) :
    ∃ s, CheckedTrace permissions start s ∧
      s.pc = coreAMD64WriteCompactSizeBase +
        (if n < 253 then 192 else if n < 65536 then 144 else 67) ∧
      s.regs 6 = word n ∧ s.regs 7 = writerContext ∧ CompactLive start s n bytes nested := by
  obtain ⟨code, ex⟩ := h.images.1
  have top := h.stack.1
  have tls : UserSpan permissions.readable (start.fsBase + 40) 8 := by
    rw [h.thread.1]
    exact readable (by decide)
  have gap : DisjointRead (countBase nested) 56 (start.fsBase + 40) 8 := by
    rw [h.thread.1]
    exact (by cases nested <;> exact separate (by decide) (by decide) (by decide))
  obtain ⟨_, mid, first, pc, fs, mem, sp, bp, bx, rs, rd, a, b, c, d⟩ :=
    Eval.Compact.save (sp := countBase nested) (f := start.flags) code ex top
      (by cases nested <;> exact writable (by decide) (by decide)) tls gap
  rw [show coreAMD64WriteCompactSizeBase + 0 = start.pc by rw [h.pc]; rfl] at first
  obtain ⟨_, s, last, site, thread, heap, rsp, rbp, rbx, rsi, rdi, e, g, j, k⟩ :=
    Eval.Compact.width (f := mid.flags) (fs := mid.fsBase)
      (Eval.preserve first code ex) ex (rs.trans h.args.2) h.bounds.1
  rw [← pc] at last
  have same : CheckedTrace permissions start s := first.trans last
  have frame : Scan.Framed start.mem s.mem (countBase nested) 56 := by
    rw [heap, mem]
    exact compactSavedFrame start nested
  refine ⟨s, same, site, rsi.trans (rs.trans h.args.2), rdi.trans (rd.trans h.args.1),
    rsp.trans sp, ⟨rbx.trans (bx.trans h.args.2), rbp.trans (bp.trans h.args.1)⟩,
    ⟨e.trans a, g.trans b, j.trans c, k.trans d⟩,
    ⟨thread.trans (fs.trans h.thread.1), same.direction.trans h.thread.2⟩,
    ?_, ?_, h.prior.after frame
      (by cases nested <;> exact separate (by decide) (by decide) (by decide))⟩
  · rw [heap, mem]
    exact compactSavedWords start nested
  intro a len low _
  cases nested <;> exact frame _ _ (low.storeField 4104 56 (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
