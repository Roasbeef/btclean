import BtcLean.Impl.ISA.RV64.KeyPathData
import BtcLean.Impl.ISA.RV64.LoopFrame
import BtcLean.Impl.ISA.RV64.ScriptHashSaveRun

/-!
  # The Taproot data of the engine is ready on RV64

  This joins the blocks of verifyWitnessProgram between the allocation of the
  Taproot data and the count of the items without the annex.

  Checked claims:
  * The engine then holds the object, and the items without the annex are left.
  * The object has the start values of a tapscript and the slice of the annex.
  * Only the object and one field of the engine changed.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner)
open BtcLean.Impl.ISA.RV64.Taproot (Quiet)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {m : Memory} {r : Nat → Word}
  {sp g vm o wit data len cap : Word} {d n k : Nat}

/-- The ranges that the function changes. -/
abbrev written (vm o : Word) : List (Word × Nat) := [(o, 72), (vm + 424#64, 8)]

/-- The last of two items is an annex. -/
structure AnnexAt (p : Permissions) (I : Word → Prop) (m : Memory) (vm wit data len cap : Word) :
    Prop where
  /-- Its header. -/
  header : readLE m (wit + 24) 8 = data ∧ readLE m (wit + 32) 8 = len ∧ readLE m (wit + 40) 8 = cap
  /-- It is not empty. -/
  some_ : len ≠ 0
  /-- Its first byte is an input. -/
  first : Span (fun x => p.readable x ∧ Wide I vm x) data 1
  /-- This byte is the annex tag. -/
  tag : readLE m data 1 = 0x50

/-- Of two items with an annex one is left. -/
theorem AnnexAt.kept (h : AnnexAt p I m vm wit data len cap) :
    Kept p I m vm wit 2 1 data len cap := by
  have at_ : lastRow wit 2 = wit + 24 := rfl
  refine .inr ⟨le_rfl, .inr ⟨rfl, ?_, h.some_, h.first, h.tag⟩⟩
  rw [at_, BitVec.add_assoc, BitVec.add_assoc]
  exact h.header

/-- The new object with the stored annex differs only in the listed ranges. -/
theorem opened_changes (x : Word) : Changes (written vm o) m (opened m vm o x) := by
  unfold opened
  refine .trans (.trans (.store (off := 24) (List.mem_cons_self ..) (by decide) rfl _ _)
    (.store (off := 60) (List.mem_cons_self ..) (by decide) rfl _ _))
    (.store (off := 0) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by decide)
      (BitVec.add_zero _).symm _ _)

/-- The annex changes only the object. -/
theorem annexStored_changes : Changes (written vm o) m (annexStored m o data len cap) := by
  unfold annexStored
  exact .trans (.trans (.store (off := 8) (List.mem_cons_self ..) (by decide) rfl _ _)
    (.store (off := 16) (List.mem_cons_self ..) (by decide) rfl _ _))
    (.store (off := 0) (List.mem_cons_self ..) (by decide) (BitVec.add_zero _).symm _ _)

/-- An input keeps its value. -/
theorem clearInput (own : GoOwned p H ⟨sp, d, 424⟩ I vm 440 m)
    (new : GoOwned p H ⟨sp, d, 424⟩ I o 72 m) {b : Word} {k : Nat} (span : Span I b k) :
    Clear (written vm o) b k := by
  intro q mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact fun i hi => new.apart _ (span.2 i hi)
  exact DisjointRead.storeField (fun i hi => own.apart _ (span.2 i hi)) 424 8 (by decide)

/-- An input or a lower field of the engine keeps its value. -/
theorem clearWide (own : GoOwned p H ⟨sp, d, 424⟩ I vm 440 m)
    (new : GoOwned p H ⟨sp, d, 424⟩ I o 72 m) (apart : DisjointRead o 72 vm 440) {b : Word}
    {k : Nat} (span : Span (Wide I vm) b k) : Clear (written vm o) b k := by
  intro q mem i hi
  rcases span.2 i hi with one | one
  · have h := clearInput own new (b := b + word i) (k := 1)
      ⟨by have := (b + word i).isLt; omega, fun j hj => by
        obtain rfl : j = 0 := by omega
        simpa using one⟩ q mem 0 (by decide)
    simpa using h
  have back : b + word i = vm + word (b + word i - vm).toNat := by
    rw [word, word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm vm,
      BitVec.sub_add_cancel]
  change (b + word i - vm).toNat < 424 at one
  change q.2 ≤ (b + word i - q.1).toNat
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · rw [back]
    exact apart _ (by omega)
  dsimp only
  generalize b + word i = x at one ⊢
  clear back span own new
  bv_omega

/-- A word of the frame keeps its value. -/
theorem clearSlot (f : GoFrame p H ⟨sp, d, 424⟩ g I m m)
    (own : GoOwned p H ⟨sp, d, 424⟩ I vm 440 m)
    (new : GoOwned p H ⟨sp, d, 424⟩ I o 72 m) {off k : Nat} (fits : off + k ≤ 424) :
    Clear (written vm o) (sp + word off) k := by
  intro q mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact (new.frame f fits).flip
  exact (own.frame f fits).flip.storeField 424 8 (by decide)

/-- The function fills the new object. -/
theorem fillRun (code : Linked p (Wide I vm) m (verify, btcdRV64VerifyWitnessProgram))
    (quiet : Quiet p (Wide I vm) m) (f : GoFrame p H ⟨sp, d, 424⟩ g I m m)
    (own : GoOwned p H ⟨sp, d, 424⟩ I vm 440 m) (align : vm.toNat % 8 = 0)
    (new : GoOwned p H ⟨sp, d, 424⟩ I o 72 m) (newAligned : o.toNat % 8 = 0)
    (apart : DisjointRead o 72 vm 440) (top : r 2 = sp) (reply : r 10 = o)
    (slots : readLE m (sp + 392) 8 = vm ∧ readLE m (sp + 400) 8 = wit ∧
      readLE m (sp + 408) 8 = word n)
    (rows : Span (fun x => p.readable x ∧ Wide I vm x) wit (24 * n))
      (rowsAligned : wit.toNat % 8 = 0)
    (last : Kept p I m vm wit n k data len cap) (zero : ∀ i < 72, m (o + word i) = 0) :
    CheckedArrives p ⟨verify + 1922, r, m⟩ fun t =>
      t.pc = verify + 2096 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 5 = vm ∧
        t.regs 12 = word k ∧ t.regs 22 = wit ∧ t.regs 7 = 24 ∧ Changes (written vm o) m t.mem ∧
        readLE t.mem (vm + 424) 8 = o ∧
        TapData m wit n k (readLE m (sp + 148) 4) o t.mem := by
  have frame : Span p.readable sp 424 := f.held.base f.held.read
  have flag : DataAccess p.readable btcdRV64Barrier 4 :=
    ⟨by decide, quiet.1.mono fun _ h => h.1⟩
  have flagIn : Span (Wide I vm) btcdRV64Barrier 4 := quiet.1.mono fun _ h => h.2
  have safe : DisjointRead o 72 verify btcdRV64VerifyWitnessProgram.size :=
    clearWide own new apart code.2.1 _ (.head _)
  have away : DisjointRead o 72 btcdRV64Barrier 4 := clearWide own new apart flagIn _ (.head _)
  have gap : DisjointRead o 72 sp 424 := by
    have h := (new.frame f (off := 0) (l := 424) (by dsimp only; omega)).flip
    rwa [show sp + word 0 = sp from BitVec.add_zero _] at h
  refine CheckedArrives.next (openRun code.2.2 code.1 safe frame f.aligned own.write align
    new.write newAligned flag
    quiet.2 away gap top reply slots.1) ?_
  rintro ⟨pc, r1, m1⟩ ⟨x, at1, top1, thread1, engine1, mem1, low⟩
  dsimp only at at1 top1 thread1 engine1 mem1 low
  subst pc mem1
  have ch := opened_changes (m := m) (vm := vm) (o := o) x
  have mapped := ch.mapped (clearWide own new apart code.2.1) code.2.2
  have slot (off : Nat) (fits : off + 8 ≤ 424) :
      readLE (opened m vm o x) (sp + word off) 8 = readLE m (sp + word off) 8 :=
    ch.read (clearSlot f own new fits)
  have held : readLE (opened m vm o x) (vm + 424) 8 = o := Scan.read_eight _ _ _
  have filled := opened_data (wit := wit) (n := n) apart zero low
  have few : n < 2 ^ 60 := by
    have := rows.1
    omega
  have kept := last.move (m' := opened m vm o x) (rows.mono fun _ h => h.2)
    fun span => ch.read (clearWide own new apart span)
  have list := (slot 400 (by decide)).trans slots.2.1
  have count := (slot 408 (by decide)).trans slots.2.2
  rcases kept with ⟨rfl, rfl⟩ | ⟨two, kept⟩
  · refine CheckedArrives.next (plainRun mapped code.1 frame f.aligned top1 engine1 list count) ?_
    rintro t ⟨pc, t2, t27, t5, t12, t22, t7, mem⟩
    exact ⟨t, .refl, pc, t2, t27.trans thread1, t5, t12, t22, t7, by rw [mem]; exact ch,
      by rw [mem]; exact held, by rw [mem]; exact filled⟩
  have row := lastRow_span (rows.mono fun _ h => h.1) (by omega : 0 < n)
  have even := lastRow_aligned (n := n) rowsAligned
  rcases kept with ⟨rfl, bare⟩ | ⟨rfl, annex⟩
  · refine CheckedArrives.next (bareRun mapped code.1 frame f.aligned top1 engine1 list count
      ⟨two, few⟩ row even ⟨rfl, rfl⟩ (bare.imp_right fun ⟨span, tag⟩ =>
        ⟨⟨Nat.mod_one _, span.mono fun _ h => h.1⟩, tag⟩)) ?_
    rintro t ⟨pc, t2, t27, t5, t12, t22, t7, mem⟩
    exact ⟨t, .refl, pc, t2, t27.trans thread1, t5, t12, t22, t7, by rw [mem]; exact ch,
      by rw [mem]; exact held, by rw [mem]; exact filled⟩
  refine CheckedArrives.next (annexRun mapped code.1 safe frame f.aligned own.read align new.write
    newAligned flag ((ch.read (clearWide own new apart flagIn)).trans quiet.2) away top1 engine1
    held
    list count ⟨two, few⟩ row even annex.header annex.some_
    ⟨Nat.mod_one _, annex.first.mono fun _ h => h.1⟩ annex.tag) ?_
  rintro t ⟨pc, t2, t27, t5, t12, t22, t7, mem⟩
  refine ⟨t, .refl, pc, t2, t27.trans thread1, t5, t12, t22, t7, ?_, ?_, ?_⟩
  · rw [mem]
    exact ch.trans annexStored_changes
  rotate_left
  · rw [mem]
    have old : Annexed p I m vm (lastRow wit n) data len cap := by
      rcases last with ⟨rfl, -⟩ | ⟨-, ⟨same, -⟩ | ⟨-, old⟩⟩
      · omega
      · omega
      · exact old
    obtain ⟨rfl, rfl, rfl⟩ := old.header
    exact annex_data filled two old.some_
  rw [mem, annexStored]
  have far := apart.field 424 8 (by decide)
  have far0 := far.storeField 0 8 (by decide)
  rw [show o + BitVec.ofNat 64 0 = o from BitVec.add_zero _] at far0
  exact (far0.read_store _ _).trans (((far.storeField 16 8 (by decide)).read_store _ _).trans
    (((far.storeField 8 8 (by decide)).read_store _ _).trans held))

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
