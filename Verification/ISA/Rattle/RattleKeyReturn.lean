import RattleEncodingInput
import RattleReturnBlock

/-!
  # The public key checker's two flags and return

  Checked claims:
  * The bits at positions fifteen and eleven select the nil return.
  * Both decoders reach the same RET and restore the original frame.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.Btcd.RiscV (DisjointRead)
open BtcLean.Impl.ISA.X86.Execute (encodingWrites EncodingSkip EncodingReturned)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {s : State} {sp fs bits : Word}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add _

/-- When the two policy bits are clear, five cycles read the receiver
flags and branch to the key checker's nil-error epilogue. -/
theorem key_guard
    (mapped : Mapped btcdAMD64CheckPubKeyEncodingBase btcdAMD64CheckPubKeyEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckPubKeyEncodingBase
      btcdAMD64CheckPubKeyEncoding.size)
    (access : UserSpan p.readable (r 0) 4) (aligned : (r 0).toNat % 4 = 0)
    (flags : readLE m (r 0) 4 = bits)
    (skip : EncodingSkip 252 ((bits.truncate 32).zeroExtend 64)) :
    Segment p ⟨btcdAMD64CheckPubKeyEncodingBase + 23, r, f, m, fs⟩ (fun k t =>
      k = 5 ∧ t.pc = btcdAMD64CheckPubKeyEncodingBase + 252 ∧ t.regs 4 = r 4 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m) := by
  rattle_block mapped
  simp only [zeroAdd]
  erw [show r 0 + 0#64 = r 0 from BitVec.add_zero _]
  refine ⟨access, aligned, ?_⟩
  rw [flags, ite_eq_left (by simpa using skip.2.2 rfl)]
  rattle_block mapped
  rw [ite_eq_left (by simpa using skip.1)]
  exact Segment.stop (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The key checker's five final cycles restore RBP, pop the return
address and leave both Go error registers zero. -/
theorem key_nil_exit
    (mapped : Mapped btcdAMD64CheckPubKeyEncodingBase btcdAMD64CheckPubKeyEncoding s.mem)
    (ex : UserSpan p.executable btcdAMD64CheckPubKeyEncodingBase
      btcdAMD64CheckPubKeyEncoding.size)
    (pc : s.pc = btcdAMD64CheckPubKeyEncodingBase + 252)
    (read : UserSpan p.readable sp 72) (top : s.regs 4 = sp) (aligned : sp.toNat % 8 = 0)
    (target : (readLE s.mem (sp + 48) 8).toNat < 2 ^ 47) :
    ReturnSegment p s (fun k t => k = 5 ∧ NilExit s sp t) := by
  obtain ⟨site, r, f, m, fs⟩ := s
  dsimp only at pc top mapped target
  subst site
  rattle_return mapped
  simp (config := { decide := true }) only [top, BitVec.reduceAdd, NilExit, put_apply, ↓reduceIte]
  refine ⟨Spend.xSlot read (by decide), frame_slot aligned (by decide),
    Spend.xSlot read (by decide), frame_slot aligned (by decide), target, ?_⟩
  exact ⟨rfl, rfl, trivial⟩

#assert_axioms key_guard
#assert_axioms key_nil_exit

end BtcLean.Impl.ISA.X86.Rattle
