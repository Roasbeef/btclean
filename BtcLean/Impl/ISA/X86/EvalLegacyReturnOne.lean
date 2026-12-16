import BtcLean.Impl.ISA.X86.EvalLegacyRestore
import BtcLean.Impl.ISA.X86.EvalLegacyConstant

/-!
  # Returning the x86-64 missing-output digest

  The result buffer may be unaligned. It lies outside the saved
  frame, return link and thread guard. The routine copies the pinned
  constant and then takes its ordinary checked return path.

  Checked claims:
  * The linked result block and RET restore the caller and return the
    exact bytes of the independent missing-output digest.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

variable {i : Nat} {method : UInt8}

/-- The special destination reaches a checked RET with the original
caller state and the complete result at the pointer in RAX. -/
theorem AtChoice.returnOne
    (h : AtChoice p coreAMD64SignatureHashBase sp s i method t 2143)
    (code : Mapped coreAMD64SignatureHashBase coreAMD64SignatureHash s.mem)
    (ex : UserSpan p.executable coreAMD64SignatureHashBase coreAMD64SignatureHash.size)
    (top : s.regs 4 = sp + 792) (valid : (readLE s.mem (s.regs 4) 8).toNat < 2 ^ 47)
    (read : UserSpan p.readable sp 800) (tls : UserSpan p.readable (s.fsBase + 40) 8)
    (image : Mapped coreAMD64LegacyOneBase coreAMD64LegacyOne t.mem)
    (data : UserSpan p.readable coreAMD64LegacyOneBase 32)
    (write : UserSpan p.writable (s.regs 7) 32)
    (localGap : DisjointRead (s.regs 7) 32 sp 800)
    (guardGap : DisjointRead (s.regs 7) 32 (s.fsBase + 40) 8)
    (tlsGap : DisjointRead sp 792 (s.fsBase + 40) 8) :
    ∃ y, Restored p s t y ∧ y.mem = oneStore t.mem (s.regs 7) ∧
      ∀ j, ∀ hj : j < Script.Sighash.one.bytes.length,
        y.mem (y.regs 0 + word j) = Script.Sighash.one.bytes[j].toBitVec := by
  obtain ⟨_, u, path, pc, thread, mem, stack⟩ :=
    constant (f := t.flags) (fs := t.fsBase) (Eval.preserve h.path code ex) ex h.top
      (Spend.xSlot read (by decide)) h.slots.2.2.2.1 image data write
  rw [← h.pc] at path
  have frame : Scan.Framed t.mem u.mem (s.regs 7) 32 := mem.symm ▸ oneStore_frame _ _
  have guard := (frame _ _ guardGap).trans (h.frame _ _ tlsGap)
  obtain ⟨y, ret, same⟩ :=
    h.finish code ex top valid read tls path pc stack (thread.trans h.tls) guard (by
      intro off belongs
      apply frame
      simp only [List.mem_cons, List.not_mem_nil, or_false] at belongs
      rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact localGap.field _ 8 (by decide))
  refine ⟨y, ret, same.trans mem, ?_⟩
  rw [same, mem, ret.result]
  exact oneStore_bytes _ _

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
