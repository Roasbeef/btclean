import BtcLean.Impl.ISA.X86.VerifyUnlockCompactReply

/-!
  # The CompactSize caller after the actual return

  The three final writes use different return links. All three paths
  run the guard comparison and restore the two nonvolatile registers
  before returning to the invoking serializer.

  Checked claims:
  * An intact helper at each terminal continuation retires a checked RET,
    preserving the completed prefix and the caller's live memory.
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

/-- The public helper return after its last nested SHA response. -/
structure CompactExit (start s out : State) (bytes : List UInt8)
    (nested : Bool := false) : Prop where
  /-- The path retires the helper's actual checked RET. -/
  path : Returns permissions s (· = out)
  /-- The caller regains its original program counter and stack. -/
  caller : out.pc = readLE start.mem (countBase nested + 56) 8 ∧
    out.regs 4 = (countBase nested + 64)
  /-- The six nonvolatile general registers are restored. -/
  kept : out.regs 3 = start.regs 3 ∧ out.regs 5 = start.regs 5 ∧
    out.regs 12 = start.regs 12 ∧ out.regs 13 = start.regs 13 ∧
    out.regs 14 = start.regs 14 ∧ out.regs 15 = start.regs 15
  /-- The original thread resumes with DF clear. -/
  thread : out.fsBase = 0x6000 ∧ out.directionFlag = false
  /-- The helper retains its exact permitted write footprint. -/
  frame : CompactFrame start.mem out.mem nested
  /-- The reached receiver contains all the bytes processed so far. -/
  data : Core.Sha.Buffered out.mem writerContext bytes

/-- The last write leaves the guard, the two spills and the original
link available for the checked epilogue at offset 109. -/
theorem CompactLive.finish {off : Word} (h : CompactLive start s n bytes nested)
    (entry : CompactEntry start n data nested)
    (site : s.pc = coreAMD64WriteCompactSizeBase + off)
    (last : (off = 212 ∨ off = 187) ∨ off = 109) :
    ∃ out, CompactExit start s out bytes nested := by
  obtain ⟨code, ex⟩ := (entry.images.after h.frame.span (countWritable nested)).1
  have jump : CheckedTrace permissions
      ⟨coreAMD64WriteCompactSizeBase + off, s.regs, s.flags, s.mem, s.fsBase⟩
      ⟨coreAMD64WriteCompactSizeBase + 109, s.regs, s.flags, s.mem, s.fsBase⟩ := by
    rcases last with old | rfl
    · exact Eval.Compact.jump code ex old
    exact .refl
  rw [← site] at jump
  have link : readLE s.mem (countBase nested + 56) 8 = readLE start.mem (countBase nested + 56) 8 :=
    h.frame (countBase nested + 56) 8
      (by cases nested <;> exact separate (by decide) (by decide) (by decide))
      (by cases nested <;> exact separate (by decide) (by decide) (by decide))
  have tls : UserSpan permissions.readable (s.fsBase + 40) 8 := by
    rw [h.thread.1]
    exact readable (by decide)
  obtain ⟨bx, bp, guard⟩ := h.slots
  have saved : readLE s.mem (countBase nested + 24) 8 = readLE s.mem (s.fsBase + 40) 8 := by
    rw [guard, entry.thread.1, h.thread.1]
    exact (h.frame _ _
      (by cases nested <;> exact separate (by decide) (by decide) (by decide))
      (by cases nested <;> exact separate (by decide) (by decide) (by decide))).symm
  obtain ⟨ret, out, rest, decoded, done, pc, mem, fs, top, rbx, rbp, a, b, c, d⟩ :=
    Eval.Compact.leave (f := s.flags) code ex h.top
      (by cases nested <;> exact readable (by decide)) tls saved
      (by rw [link]; exact entry.stack.2)
  have path : CheckedTrace permissions s ret := jump.trans rest
  obtain ⟨x, y, z, w⟩ := h.kept
  refine ⟨out, ⟨ret, out, path, decoded, done, rfl⟩, ⟨pc.trans link, top⟩,
    ⟨rbx.trans bx, rbp.trans bp, a.trans x, b.trans y, c.trans z, d.trans w⟩,
    ⟨fs.trans h.thread.1, (CheckedTrace.direction (path.tail done)).trans h.thread.2⟩,
    ?_, ?_⟩
  · rw [mem]
    exact h.frame
  rw [mem]
  exact h.data

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
