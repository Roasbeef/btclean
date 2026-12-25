import BtcLean.Impl.ISA.X86.GoMakes
import BtcLean.Impl.ISA.X86.GoOpcodes
import BtcLean.Impl.ISA.X86.PayToHashCopy
import BtcLean.Impl.ISA.X86.PayToHashDigest
import BtcLean.Impl.ISA.X86.PayToHashPop

/-!
  # The parts of btcd's HASH160 opcode on x86-64

  Checked claims:
  * The opcode asks for the top item, for a new array of 20 bytes and for the
    hash of the item.
  * It copies the digest to the new array and pushes the array.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash.Hash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpCheckSig (Items)
open BtcLean.Impl.ISA.X86.Pop (top_slot)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64OpcodeHash160Base

/-- The place of the write barrier flag. -/
theorem barrier : here + 8666896#64 = btcdAMD64Barrier := by decide

/-- The frame of the routine and its argument slots. -/
abbrev layout : Layout := ⟨104, 40⟩

/-- The words of the frame after the pop: the item, the engine and the return
address. -/
abbrev saved (ptr room vm link : Word) (len : Nat) : Fields :=
  [(80, 8, ptr), (64, 8, word len), (72, 8, room), (144, 8, vm), (104, 8, link)]

variable {p : Permissions} {H : GoHeap} {sp g link vm ptr room obj : Word} {depth cost len : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {l : Fields} {bytes : List UInt8}

/-- The opcode asks for the top item. -/
theorem enter (h : Kept p H layout sp g depth I start first [(104, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeHash160)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 104) g s) (at_ : s.regs 6 = vm)
    (engine : UserSpan p.readable vm 1) :
    CheckedArrives p s fun u => ∃ m, Kept p H layout sp g depth I start first
        [(144, 8, vm), (104, 8, link)] 0 m ∧
      Enters btcdAMD64NipNBase (here + 42) sp g m u ∧ u.regs 0 = vm + 288 ∧ u.regs 3 = 0 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code k text run 104 96 [(104, 8, link)]
  simp only [at_]
  go_put user code k text 144 8 (vm) rfl
  go_step text run [at_]
  exact ⟨engine, k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- The opcode saves the item and asks for an array of 20 bytes. -/
theorem save (h : Kept p H layout sp g depth I start first [(144, 8, vm), (104, 8, link)] cost
      s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeHash160)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 42) sp g s) (r0 : s.regs 0 = ptr)
    (r3 : s.regs 3 = word len) (r1 : s.regs 1 = room) (r7 : s.regs 7 = 0) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first (saved ptr room vm link len) cost m ∧
      Enters btcdAMD64NewObjectBase (here + 78) sp g m u ∧ u.regs 0 = GoType.twenty.base := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r7]
  rw [ite_eq_right (by decide)]
  go_step text run [r1]
  go_put user code k text 72 8 (room) rfl
  go_step text run [r3]
  go_put user code k text 64 8 (word len) rfl
  go_step text run [r0]
  go_put user code k text 80 8 (ptr) rfl
  go_step text run []
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2350176#64 = btcdAMD64DigestTypeBase by decide⟩

/-- The opcode asks for the hash of the item. -/
theorem ask (h : Kept p H layout sp g depth I start first (saved ptr room vm link len) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeHash160)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 78) sp g s) (r0 : s.regs 0 = obj) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first ((88, 8, obj) :: saved ptr room vm link len) cost
        m ∧
      Enters btcdAMD64Hash160Base (here + 103) sp g m u ∧ u.regs 0 = ptr ∧
      u.regs 3 = word len ∧ u.regs 1 = room := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r0]
  go_put user code k text 88 8 (obj) rfl
  go_step text run [known% k 80 8 (ptr), known% k 64 8 (word len), known% k 72 8 (room)]
  exact ⟨k.get user 80 8 (by decide), k.get user 64 8 (by decide), k.get user 72 8 (by decide),
    k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl⟩

/-- The opcode copies the digest to the new array. -/
theorem copy (h : Kept p H layout sp g depth I start first
      ((88, 8, obj) :: saved ptr room vm link len) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeHash160)) (user : Canonical p)
    (run : Runs (here + 103) sp g s) (digest : Digest sp bytes s.mem)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I obj 20 s.mem)
    (free : ∀ i, i < 20 → ¬H.live first (obj + word i)) :
    CheckedArrives p s fun u => Runs (here + 129) sp g u ∧
      Kept p H layout sp g depth I start first ((88, 8, obj) :: saved ptr room vm link len) cost
        u.mem ∧ Digest obj bytes u.mem ∧ GoOwned p H ⟨sp, depth, layout.top⟩ I obj 20 u.mem ∧
      u.regs 1 = obj := by
  have ex := code.1
  have k := h
  have text := code.now h.frame
  dsimp only at text ex
  have fits : 20 ≤ layout.top := by decide
  have access := copy_access user h.frame own fits
  have apart : DisjointRead obj 20 sp 20 := by
    simpa [word] using (own.frame h.frame (off := 0) (l := 20)
      (show 0 + 20 ≤ layout.top by decide)).flip
  obtain ⟨half, last⟩ := copied_code (sp := sp) user own text ex
  have moves := copied apart s.mem
  refine from_pc run.pc ?_
  go_step text run [known% k 88 8 (obj)]
  refine ⟨k.get user 88 8 (by decide), access.1.1, access.1.2, ?_⟩
  change CheckedArrives p ⟨_, _, _, halfMoved s.mem sp obj, _⟩ _
  have k := h.object own free moves.1
  have still := own.after (GoHeap.Grown.plain fun x used => moves.1 x fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    refine Nat.le_of_not_lt fun lt => (own.safe.2 _ lt).user ?_
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, show obj + (x - obj) = x by bv_omega])
  go_step half run []
  refine ⟨access.2.1, access.2.2, ?_⟩
  change CheckedArrives p ⟨_, _, _, lastMoved (halfMoved s.mem sp obj) sp obj, _⟩ _
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, k,
    fun i hi => (moves.2 i hi).trans (digest i hi), still, rfl⟩

/-- The opcode stores the header of the array in the free slot, lengthens the
stack and returns nil. -/
theorem append {rs : List (Word × Nat)} {main : Word} {n cap : Nat}
    (b : Stage p H layout rs sp g depth I start first
      ((88, 8, obj) :: saved ptr room vm link len) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeHash160)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (tables : Opcodes p I start)
    (run : Runs (here + 129) sp g s) (r1 : s.regs 1 = obj)
    (items : Items p H ⟨sp, depth, layout.top⟩ I s.mem vm main n cap)
    (count : readLE s.mem (vm + 296) 8 = word n)
    (mine : (vm + 296, 8) ∈ rs ∧ (main + word (24 * n), 24) ∈ rs) :
    CheckedArrives p s fun u => Runs link (sp + word 112) g u ∧ u.regs 0 = 0 ∧ u.regs 3 = 0 ∧
      Stage p H layout rs sp g depth I start first [] cost u.mem ∧
      readLE u.mem (vm + 296) 8 = word (n + 1) ∧
      SliceAt u.mem (main + word (24 * n)) obj 20 20 := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have next := next_length n
  have engine : readLE s.mem (sp + 144) 8 = vm := b.kept.holds (144, 8, vm) (by field_mem)
  refine from_pc run.pc ?_
  go_step text run [engine, items.table.2, items.limit.2, count, next]
  refine ⟨b.kept.get user 144 8 (by decide), user.read items.limit.1.1, user.read items.count.read,
    user.read items.table.1.1, ?_⟩
  rw [ite_eq_left (by simpa using slot_fits items)]
  go_step text run [r1]
  refine b.store user code items.count mine.1 0 8 (BitVec.add_zero _).symm (by decide)
    fun m1 eq1 b e1 text => ?_
  have slot := items.slot.after e1.grown
  go_step text run [top_slot n, ← BitVec.add_assoc, r1]
  refine b.store user code slot mine.2 8 8 rfl (by decide) fun m2 eq2 b e2 text => ?_
  go_step text run [top_slot n, ← BitVec.add_assoc, r1]
  refine b.store user code (slot.after e2.grown) mine.2 16 8 rfl (by decide)
    fun m3 eq3 b e3 text => ?_
  have quiet : readLE m3 btcdAMD64Barrier 4 = 0 := (tables.now b.kept.frame).2
  rw [← barrier] at quiet
  go_step text run [quiet]
  refine ⟨barrier ▸ user.read (tables.barrier.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run [top_slot n, ← BitVec.add_assoc, r1]
  refine b.store user code (slot.after (e2.trans e3).grown) mine.2 0 8 (BitVec.add_zero _).symm
    (by decide) fun m4 eq4 b e4 text => ?_
  have held : readLE m4 (sp + 104#64) 8 = link := b.kept.holds (104, 8, link) (by field_mem)
  go_step text run [held]
  refine ⟨b.kept.get user 96 8 (by decide), b.kept.get user 104 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩,
    b.forget (fun _ mem => absurd mem List.not_mem_nil), ?_⟩
  have still := ((e2.trans e3).trans e4).read (items.count.after e1.grown).safe
    (.single items.apart.flip)
  exact ⟨still.trans (by rw [eq1]; exact Scan.read_eight _ _ _), header_stored eq2 eq3 eq4⟩

end BtcLean.Impl.ISA.X86.PayToHash.Hash
