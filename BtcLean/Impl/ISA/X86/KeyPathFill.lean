import BtcLean.Impl.ISA.X86.KeyPathSeat
import BtcLean.Impl.ISA.X86.KeyPathStore

/-!
  # The Taproot data of the engine is ready on x86-64

  This joins the blocks of verifyWitnessProgram between the allocation of the
  Taproot data and the count of the items without the annex.

  Checked claims:
  * The engine then holds the object, and one item is left.
  * Only the object and one field of the engine changed.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (AnnexAt Wide annexStored annexStored_changes
  opened opened_changes written)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.X86.Taproot (Quiet)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {m : Memory} {r : Nat → Word}
  {f' : Flags} {fs sp g vm o wit data len cap : Word} {d n : Nat}

/-- The function fills the new object. -/
theorem fillRun (user : Canonical p)
    (code : Linked p I m (verify, btcdAMD64VerifyWitnessProgram))
    (quiet : Quiet p I m) (f : GoFrame p H ⟨sp, d, 424⟩ g I m m)
    (own : Seat p H ⟨sp, d, 424⟩ I vm m) (new : GoOwned p H ⟨sp, d, 424⟩ I o 72 m)
    (apart : DisjointRead o 72 vm 440) (top : r 4 = sp) (reply : r 0 = o)
    (slots : readLE m (sp + 392) 8 = vm ∧ readLE m (sp + 400) 8 = wit ∧
      readLE m (sp + 408) 8 = word n)
    (rows : Span (fun x => p.readable x ∧ Wide I vm x) wit (24 * n))
    (last : n = 1 ∨ n = 2 ∧ AnnexAt p I m vm wit data len cap) :
    CheckedArrives p ⟨verify + 2565, r, f', m, fs⟩ fun t =>
      t.pc = verify + 3814 ∧ Keeps t.regs r ∧ t.regs 9 = vm ∧ t.regs 13 = wit ∧
        Changes (written vm o) m t.mem ∧ readLE t.mem (vm + 424) 8 = o := by
  have frame : UserSpan p.readable sp 424 := user.read (f.held.base f.held.read)
  have flag : UserSpan p.readable btcdAMD64Barrier 4 := user.read (quiet.1.mono fun _ h => h.1)
  have flagIn : Span I btcdAMD64Barrier 4 := quiet.1.mono fun _ h => h.2
  have safe : DisjointRead o 72 verify btcdAMD64VerifyWitnessProgram.size :=
    fun i hi => new.apart _ (code.2.1.2 i hi)
  have away : DisjointRead o 72 btcdAMD64Barrier 4 := fun i hi => new.apart _ (flagIn.2 i hi)
  have gap : DisjointRead o 72 sp 424 := by
    have h := (new.frame f (off := 0) (l := 424) (by dsimp only; omega)).flip
    rwa [show sp + word 0 = sp from BitVec.add_zero _] at h
  have object := user.write new.write
  refine next (openRun code.2.2 code.1 safe frame (user.write own.write) object flag quiet.2 away
    gap top reply slots.1) ?_
  rintro ⟨pc, r1, f1, m1, fs1⟩ ⟨x, at1, keep1, engine1, mem1⟩
  dsimp only at at1 keep1 engine1 mem1
  subst pc mem1
  have top1 := keep1.1.trans top
  have ch := opened_changes (m := m) (vm := vm) (o := o) x
  have mapped := ch.mapped (clearInput own new code.2.1) code.2.2
  have slot (off : Nat) (fits : off + 8 ≤ 424) :
      readLE (opened m vm o x) (sp + word off) 8 = readLE m (sp + word off) 8 :=
    ch.read (clearSlot f own new fits)
  have held : readLE (opened m vm o x) (vm + 424) 8 = o := Scan.read_eight _ _ _
  rcases last with rfl | ⟨rfl, annex⟩
  · refine next (plainRun mapped code.1 frame top1 engine1
      ((slot 400 (by decide)).trans slots.2.1) ((slot 408 (by decide)).trans slots.2.2)) ?_
    rintro t ⟨pc, keep, t9, t13, mem⟩
    have low : t.pc.toNat < 2 ^ 47 := by rw [pc]; decide
    exact ⟨low, t, .refl, pc, keep1.trans keep, t9, t13, by rw [mem]; exact ch,
      by rw [mem]; exact held⟩
  have row (off : Nat) (fits : off + 8 ≤ 48) :
      readLE (opened m vm o x) (wit + word off) 8 = readLE m (wit + word off) 8 :=
    ch.read (clearWide own new apart ((rows.mono fun _ h => h.2).field off 8 fits))
  refine next (annexRun mapped code.1 safe frame (user.read own.read) object flag
    ((ch.read (clearInput own new flagIn)).trans quiet.2) away top1 engine1 held
    ((slot 400 (by decide)).trans slots.2.1) ((slot 408 (by decide)).trans slots.2.2)
    (user.read (rows.mono fun _ h => h.1))
    ⟨(row 24 (by decide)).trans annex.header.1, (row 32 (by decide)).trans annex.header.2.1,
      (row 40 (by decide)).trans annex.header.2.2⟩ annex.some_
    (user.read (annex.first.mono fun _ h => h.1))
    ((ch.read (clearWide own new apart (annex.first.mono fun _ h => h.2))).trans annex.tag)) ?_
  rintro t ⟨pc, keep, t9, t13, mem⟩
  have low : t.pc.toNat < 2 ^ 47 := by rw [pc]; decide
  refine ⟨low, t, .refl, pc, keep1.trans keep, t9, t13, ?_, ?_⟩
  · rw [mem]
    exact ch.trans annexStored_changes
  rw [mem, annexStored]
  have far := apart.field 424 8 (by decide)
  have far0 := far.storeField 0 8 (by decide)
  rw [show o + BitVec.ofNat 64 0 = o from BitVec.add_zero _] at far0
  exact (far0.read_store _ _).trans (((far.storeField 16 8 (by decide)).read_store _ _).trans
    (((far.storeField 8 8 (by decide)).read_store _ _).trans held))

end BtcLean.Impl.ISA.X86.WitnessKeyPath
