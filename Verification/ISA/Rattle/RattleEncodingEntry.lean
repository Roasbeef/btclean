import RattleSegmentRun
import BtcLean.Impl.ISA.X86.ExecuteEncodingStart
import BtcLean.Impl.ISA.X86.ExecuteEncodingFlags

/-!
  # The btcd signature and key checkers from their real entry points

  The goroutine guard and the caller's stack determine the first
  branch. The checked path has room for the ordinary frame. Both
  writes are those of Execute.encodingWrites.

  Checked claims:
  * Both methods reach offset 23 after six checked cycles.
  * The live arguments survive all six entry instructions.
  * The stack and frame pointers and both spills have their exact values.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
open BtcLean.Impl.Btcd.RiscV (DisjointRead storeLE)
open BtcLean.Impl.ISA.X86.Execute (encodingWrites)

variable {s t : State} {sp : Word}

/-- The callee frame and the caller's argument registers after setup. -/
def encodingRegs (r : Nat → Word) (sp : Word) : Nat → Word :=
  put (put (put r 4 (sp + 40)) 5 (sp + 40)) 4 sp

/-- The exact state immediately before the receiver flag load. -/
def encodingStartState (s : State) (sp : Word) : State :=
  ⟨btcdAMD64CheckSignatureEncodingBase + 23, encodingRegs s.regs sp,
    .compare true (sp + 40) 40, encodingWrites s.mem sp s.regs, s.fsBase⟩

/-- Aligned slots in this frame remain aligned under word addition. -/
theorem frame_slot {delta : Word} (aligned : sp.toNat % 8 = 0) (step : delta.toNat % 8 = 0) :
    (sp + delta).toNat % 8 = 0 := by
  rw [BitVec.toNat_add]
  omega

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add _
private theorem addZero (w : Word) : w + 0 = w := BitVec.add_zero _

/-- Both encoding methods pass the goroutine guard, save RBP and
reach the same receiver load layout after six processor cycles. -/
theorem encoding_entry {base : Word} {code : Array Byte} {off : Nat}
    (which : Execute.EncodingSite base code off)
    (mapped : Mapped base code s.mem)
    (ex : UserSpan p.executable base code.size)
    (pc : s.pc = base) (top : s.regs 4 = sp + 48)
    (write : UserSpan p.writable sp 72) (aligned : sp.toNat % 8 = 0)
    (guard : UserSpan p.readable (s.regs 14 + 16) 8)
    (slot : (s.regs 14 + 16).toNat % 8 = 0)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 48).toNat) :
    Segment p s (fun k t => k = 6 ∧ t =
      { encodingStartState s sp with pc := base + 23 }) := by
  obtain ⟨site, r, f, m, fs⟩ := s
  dsimp only at pc top guard slot room mapped
  subst site
  have safe := Execute.missesText write ex
  rcases which with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    rattle_block mapped
    simp only [zeroAdd, top]
    refine ⟨guard, slot, ?_⟩
    erw [ite_eq_right (Execute.above room)]
    rattle_block mapped
    simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
    refine ⟨Spend.xSlot write (by decide), frame_slot aligned (by decide), ?_⟩
    have a := mapped.afterStore 8 (r 5) (safe.storeField 40 8 (by decide))
    rattle_block a
    simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      BitVec.reduceNeg, BitVec.reduceAdd]
    refine ⟨Spend.xSlot write (by decide), frame_slot aligned (by decide), ?_⟩
    erw [addZero sp]
    exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl⟩

/-- With space above the goroutine guard, the six linked entry
instructions reach the precise receiver load state. -/
theorem signature_entry
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding s.mem)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (pc : s.pc = btcdAMD64CheckSignatureEncodingBase) (top : s.regs 4 = sp + 48)
    (write : UserSpan p.writable sp 72) (aligned : sp.toNat % 8 = 0)
    (guard : UserSpan p.readable (s.regs 14 + 16) 8)
    (slot : (s.regs 14 + 16).toNat % 8 = 0)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < (sp + 48).toNat) :
    Segment p s (fun k t => k = 6 ∧ t = encodingStartState s sp) :=
  encoding_entry (off := 1313) (.inl ⟨rfl, rfl, rfl⟩) mapped ex pc top write aligned guard slot room

#assert_axioms frame_slot
#assert_axioms encoding_entry
#assert_axioms signature_entry

end BtcLean.Impl.ISA.X86.Rattle
