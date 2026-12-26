import BtcLean.Impl.ISA.TapData
import BtcLean.Impl.ISA.X86.KeyPathSeat
import BtcLean.Impl.ISA.X86.KeyPathStore

/-!
  # The Taproot data of the engine is ready on x86-64

  This joins the blocks of verifyWitnessProgram between the allocation of the
  Taproot data and the count of the items without the annex.

  Checked claims:
  * The engine then holds the object, and the number of items without the
    annex is in a register.
  * The object holds the budget, the position of the last OP_CODESEPARATOR and
    the slice of the annex.
  * Only the object and one field of the engine changed.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (Wide annexStored annexStored_changes lastRow_span
  opened opened_changes written)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (TapData tapData_opened)
open BtcLean.Impl.ISA.X86.Taproot (Quiet)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {m : Memory} {r : Nat → Word}
  {f' : Flags} {fs sp g vm o wit data len cap x : Word} {d n k : Nat}

/-- The contents of the object, if `k` of `n` items are left without the annex. -/
def Made (m : Memory) (o budget data len cap : Word) (n k : Nat) : Prop :=
  k = n ∧ TapData m o budget 0 0 0 ∨ k + 1 = n ∧ TapData m o budget data len cap

/-- The function fills the new object. -/
theorem fillRun (user : Canonical p)
    (code : Linked p I m (verify, btcdAMD64VerifyWitnessProgram))
    (quiet : Quiet p I m) (f : GoFrame p H ⟨sp, d, 424⟩ g I m m)
    (own : Seat p H ⟨sp, d, 424⟩ I vm m) (new : GoOwned p H ⟨sp, d, 424⟩ I o 72 m)
    (apart : DisjointRead o 72 vm 440) (top : r 4 = sp) (reply : r 0 = o)
    (slots : readLE m (sp + 392) 8 = vm ∧ readLE m (sp + 400) 8 = wit ∧
      readLE m (sp + 408) 8 = word n)
    (zero : ∀ i, i < 72 → m (o + word i) = 0) (cost : readLE m (sp + 140) 4 = x &&& 0xffffffff)
    (rows : Span (fun x => p.readable x ∧ Wide I vm x) wit (24 * n))
    (last : RV64.WitnessKeyPath.Kept p I m vm wit n k data len cap) :
    CheckedArrives p ⟨verify + 2565, r, f', m, fs⟩ fun t =>
      t.pc = verify + 2757 ∧ Keeps t.regs r ∧ t.regs 9 = vm ∧ t.regs 1 = word k ∧
        t.regs 13 = wit ∧ Changes (written vm o) m t.mem ∧ readLE t.mem (vm + 424) 8 = o ∧
        Made t.mem o (x &&& 0xffffffff) data len cap n k := by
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
  rintro ⟨pc, r1, f1, m1, fs1⟩ ⟨at1, keep1, engine1, mem1⟩
  dsimp only at at1 keep1 engine1 mem1
  subst pc mem1
  rw [cost]
  have low : BitVec.zeroExtend 64 (BitVec.truncate 32 (x &&& 0xffffffff)) = x &&& 0xffffffff := by
    bv_decide
  rw [low]
  have made := tapData_opened (x := x &&& 0xffffffff) zero (apart.flip.storeField 424 8 (by decide))
  rw [BitVec.and_assoc, BitVec.and_self] at made
  generalize x &&& 0xffffffff = x at made ⊢
  have top1 := keep1.1.trans top
  have ch := opened_changes (m := m) (vm := vm) (o := o) x
  have mapped := ch.mapped (clearInput own new code.2.1) code.2.2
  have slot (off : Nat) (fits : off + 8 ≤ 424) :
      readLE (opened m vm o x) (sp + word off) 8 = readLE m (sp + word off) 8 :=
    ch.read (clearSlot f own new fits)
  have held : readLE (opened m vm o x) (vm + 424) 8 = o := Scan.read_eight _ _ _
  have low : n < 2 ^ 60 := by
    have := rows.1
    omega
  have kept := last.move (m' := opened m vm o x) (rows.mono fun _ h => h.2)
    fun span => ch.read (clearWide own new apart span)
  have list := (slot 400 (by decide)).trans slots.2.1
  have count := (slot 408 (by decide)).trans slots.2.2
  have finish {t : State} {a : Word} (h : t.pc = verify + 2757 ∧ Keeps t.regs r1 ∧ t.regs 9 = vm ∧
      t.regs 1 = a ∧ t.regs 13 = wit ∧ t.mem = opened m vm o x) (eq : a = word k) (all : k = n) :
      CheckedArrives p t fun t => t.pc = verify + 2757 ∧ Keeps t.regs r ∧ t.regs 9 = vm ∧
        t.regs 1 = word k ∧ t.regs 13 = wit ∧ Changes (written vm o) m t.mem ∧
        readLE t.mem (vm + 424) 8 = o ∧ Made t.mem o x data len cap n k := by
    obtain ⟨pc, keep, t9, t1, t13, mem⟩ := h
    exact ⟨by rw [pc]; decide, t, .refl, pc, keep1.trans keep, t9, t1.trans eq, t13,
      by rw [mem]; exact ch, by rw [mem]; exact held, .inl ⟨all, by rw [mem]; exact made⟩⟩
  rcases kept with ⟨rfl, rfl⟩ | ⟨two, kept⟩
  · exact next (plainRun mapped code.1 frame top1 engine1 list count) fun t h => finish h rfl rfl
  have row := user.read (lastRow_span (rows.mono fun _ h => h.1) (by omega : 0 < n))
  rcases kept with ⟨rfl, bare⟩ | ⟨rfl, annex⟩
  · exact next (bareRun mapped code.1 frame top1 engine1 list count ⟨two, low⟩ row ⟨rfl, rfl⟩
      (bare.imp_right fun ⟨span, tag⟩ => ⟨user.read (span.mono fun _ h => h.1), tag⟩))
      fun t h => finish h rfl rfl
  refine next (annexRun mapped code.1 safe frame (user.read own.read) object flag
    ((ch.read (clearInput own new flagIn)).trans quiet.2) away top1 engine1 held list count
    ⟨two, low⟩ row annex.header annex.some_ (user.read (annex.first.mono fun _ h => h.1))
    annex.tag) ?_
  rintro t ⟨pc, keep, t9, t1, t13, mem⟩
  refine ⟨by rw [pc]; decide, t, .refl, pc, keep1.trans keep, t9, t1, t13, ?_, ?_,
    .inr ⟨by omega, ?_⟩⟩
  · rw [mem]
    exact ch.trans annexStored_changes
  swap
  · rw [mem]
    exact made.stored
  rw [mem, annexStored]
  have far := apart.field 424 8 (by decide)
  have far0 := far.storeField 0 8 (by decide)
  rw [show o + BitVec.ofNat 64 0 = o from BitVec.add_zero _] at far0
  exact (far0.read_store _ _).trans (((far.storeField 16 8 (by decide)).read_store _ _).trans
    (((far.storeField 8 8 (by decide)).read_store _ _).trans held))

end BtcLean.Impl.ISA.X86.WitnessKeyPath
