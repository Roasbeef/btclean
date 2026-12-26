import BtcLean.Impl.ISA.X86.GoMakes
import BtcLean.Impl.ISA.X86.GoOpcodes
import BtcLean.Impl.ISA.X86.OpCheckSigBlocks
import BtcLean.Impl.ISA.X86.OpCheckSigItems
import BtcLean.Impl.ISA.X86.PopRun

/-!
  # The push of the answer in btcd's CHECKSIG opcode on x86-64

  True is a new slice with the byte one. False is the nil slice. The opcode
  stores the slice header in the slot of the removed signature, so it never
  asks for a larger table.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend (flagWord flagWord_loaded)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Pop (top_slot)
open BtcLean.Impl.ISA.X86.SigParse (Args)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link main ptr size : Word}
  {depth n cap cost : Nat} {I : Word → Prop} {start first : Memory} {s : State} {q : Args}
  {sig : List UInt8} {rs : List (Word × Nat)} {l : Fields} {flags : Script.Flags}

/-- The policy bit that forbids a failed check of a filled signature is clear. -/
theorem flagWord_failure (flags : Script.Flags) : (flagWord flags).getLsbD 9 = false := by
  cases flags
  decide +revert +kernel

/-- For a true answer the opcode allocates one byte. -/
theorem truth (h : Kept p H layout sp g depth I start first (saved q link sig) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeCheckSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Tested sp g q sig 1 s) :
    CheckedArrives p s fun u =>
      Enters btcdAMD64NewObjectBase (here + 2493) sp g s.mem u ∧ u.regs 0 = GoType.one.base := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have run := at_.run
  refine from_pc run.pc ?_
  go_step text run [at_.bit]
  rw [ite_eq_left (by decide)]
  go_step text run []
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2366112#64 = GoType.one.base by decide⟩

/-- For a false answer the opcode takes the nil slice. The policy flag that
forbids a failed check of a filled signature is off. -/
theorem falsity (h : Kept p H layout sp g depth I start first (saved q link sig) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeCheckSig)) (at_ : Tested sp g q sig 0 s)
    (untapped : UserSpan p.readable (q.vm + 424) 8 ∧ readLE s.mem (q.vm + 424) 8 = 0)
    (flagsAt : UserSpan p.readable q.vm 4 ∧ readLE s.mem q.vm 4 = flagWord flags) :
    CheckedArrives p s fun u => Runs (here + 2512) sp g u ∧ u.regs 0 = 0 ∧ u.regs 1 = 0 ∧
      u.regs 9 = q.vm ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have run := at_.run
  refine from_pc run.pc ?_
  go_step text run [at_.bit]
  rw [ite_eq_right (by decide)]
  go_step text run [at_.engine, untapped.2]
  refine ⟨untapped.1, ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run [at_.bit]
  rw [ite_eq_right (by decide)]
  go_step text run [at_.engine, flagsAt.2]
  refine ⟨flagsAt.1, ?_⟩
  rw [flagWord_loaded, flagWord_failure, ite_eq_left (by decide)]
  go_step text run [at_.bit]
  rw [ite_eq_right (by decide)]
  go_step text run []
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, rfl, rfl, at_.engine, rfl⟩

/-- The place of the write barrier flag. -/
theorem barrier : here + 8666000#64 = btcdAMD64Barrier := by decide

/-- Three stores write the words of a slice header with equal length and capacity. -/
theorem header_stored {m1 m2 m3 m4 : Memory} {a : Word} (one : m2 = storeLE 8 m1 (a + 8) size)
    (two : m3 = storeLE 8 m2 (a + 16) size) (three : m4 = storeLE 8 m3 a ptr) :
    SliceAt m4 a ptr size size := by
  rw [show a = a + 0 from (BitVec.add_zero a).symm] at three
  subst one two three
  refine ⟨Scan.read_eight _ _ _, ?_, ?_⟩ <;>
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]

/-- The opcode stores a slice header with equal length and capacity in the free
slot, lengthens the stack and returns nil. -/
theorem append (b : Stage p H layout rs sp g depth I start first l cost s.mem)
    (known : (1056, 8, link) ∈ l) (code : Linked p I start (here, btcdAMD64OpcodeCheckSig))
    (user : Canonical p) (canonical : link.toNat < 2 ^ 47) (tables : Opcodes p I start)
    (run : Runs (here + 2512) sp g s) (r0 : s.regs 0 = size) (r1 : s.regs 1 = ptr)
    (r9 : s.regs 9 = q.vm) (items : Items p H ⟨sp, depth, layout.top⟩ I s.mem q.vm main n cap)
    (count : readLE s.mem (q.vm + 296) 8 = word n)
    (mine : (q.vm + 296, 8) ∈ rs ∧ (main + word (24 * n), 24) ∈ rs) :
    CheckedArrives p s fun u => Runs link (sp + word 1064) g u ∧ u.regs 0 = 0 ∧ u.regs 3 = 0 ∧
      Stage p H layout rs sp g depth I start first [] cost u.mem ∧
      readLE u.mem (q.vm + 296) 8 = word (n + 1) ∧
      SliceAt u.mem (main + word (24 * n)) ptr size size := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have next : word n + 1 = word (n + 1) := by
    rw [word, word, BitVec.ofNat_add]
    rfl
  refine from_pc run.pc ?_
  go_step text run [r9, items.table.2, items.limit.2, count, next]
  refine ⟨user.read items.limit.1.1, user.read items.count.read, user.read items.table.1.1, ?_⟩
  have room := items.room
  have small := items.small
  have fit : ¬(word cap).toNat < (word (n + 1)).toNat := by
    rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [ite_eq_left (by simpa using fit)]
  go_step text run [r9, r0, r1]
  refine b.store user code items.count mine.1 0 8 (BitVec.add_zero _).symm (by decide)
    fun m1 eq1 b e1 text => ?_
  have slot := items.slot.after e1.grown
  go_step text run [top_slot n, ← BitVec.add_assoc, r0, r1]
  refine b.store user code slot mine.2 8 8 rfl (by decide) fun m2 eq2 b e2 text => ?_
  go_step text run [top_slot n, ← BitVec.add_assoc, r0, r1]
  refine b.store user code (slot.after e2.grown) mine.2 16 8 rfl (by decide)
    fun m3 eq3 b e3 text => ?_
  have quiet : readLE m3 (here + 8666000#64) 4 = 0 := (tables.now b.kept.frame).2
  go_step text run [quiet]
  refine ⟨barrier ▸ user.read (tables.barrier.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run [top_slot n, ← BitVec.add_assoc, r1]
  refine b.store user code (slot.after (e2.trans e3).grown) mine.2 0 8 (BitVec.add_zero _).symm
    (by decide) fun m4 eq4 b e4 text => ?_
  have held : readLE m4 (sp + 1056#64) 8 = link := b.kept.holds (1056, 8, link) known
  go_step text run [held]
  refine ⟨b.kept.get user 1048 8 (by decide), b.kept.get user 1056 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩,
    b.forget (fun _ mem => absurd mem List.not_mem_nil), ?_⟩
  have still := ((e2.trans e3).trans e4).read (items.count.after e1.grown).safe
    (.single items.apart.flip)
  exact ⟨still.trans (by rw [eq1]; exact Scan.read_eight _ _ _), header_stored eq2 eq3 eq4⟩

/-- For an empty signature the opcode appends at another place. It first loads
the header of the stack. -/
theorem reload (h : Kept p H layout sp g depth I start first l cost s.mem)
    (engine : (1096, 8, q.vm) ∈ l) (code : Linked p I start (here, btcdAMD64OpcodeCheckSig))
    (user : Canonical p) (run : Runs (here + 2793) sp g s)
    (items : Items p H ⟨sp, depth, layout.top⟩ I s.mem q.vm main n cap)
    (count : readLE s.mem (q.vm + 296) 8 = word n) :
    CheckedArrives p s fun u => Runs (here + 2903) sp g u ∧ u.regs 0 = main ∧
      u.regs 2 = q.vm ∧ u.regs 3 = word (n + 1) ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have next : word n + 1 = word (n + 1) := by
    rw [word, word, BitVec.ofNat_add]
    rfl
  have vm : readLE s.mem (sp + 1096) 8 = q.vm := h.holds (1096, 8, q.vm) engine
  refine from_pc run.pc ?_
  go_step text 2903 run [vm, items.table.2, items.limit.2, count, next]
  refine ⟨h.get user 1096 8 (by decide), user.read items.limit.1.1,
    user.read items.count.read, user.read items.table.1.1, ?_⟩
  have room := items.room
  have small := items.small
  have fit : ¬(word cap).toNat < (word (n + 1)).toNat := by
    rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [ite_eq_left (by simpa using fit)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, rfl, rfl, rfl, rfl⟩

/-- For an empty signature the opcode stores the nil slice and returns nil. -/
theorem drop (b : Stage p H layout rs sp g depth I start first l cost s.mem)
    (known : (1056, 8, link) ∈ l) (code : Linked p I start (here, btcdAMD64OpcodeCheckSig))
    (user : Canonical p) (canonical : link.toNat < 2 ^ 47) (tables : Opcodes p I start)
    (run : Runs (here + 2903) sp g s) (r0 : s.regs 0 = main) (r2 : s.regs 2 = q.vm)
    (r3 : s.regs 3 = word (n + 1))
    (items : Items p H ⟨sp, depth, layout.top⟩ I s.mem q.vm main n cap)
    (mine : (q.vm + 296, 8) ∈ rs ∧ (main + word (24 * n), 24) ∈ rs) :
    CheckedArrives p s fun u => Runs link (sp + word 1064) g u ∧ u.regs 0 = 0 ∧ u.regs 3 = 0 ∧
      Stage p H layout rs sp g depth I start first [] cost u.mem ∧
      readLE u.mem (q.vm + 296) 8 = word (n + 1) ∧
      SliceAt u.mem (main + word (24 * n)) 0 0 0 := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r2, r3]
  refine b.store user code items.count mine.1 0 8 (BitVec.add_zero _).symm (by decide)
    fun m1 eq1 b e1 text => ?_
  have slot := items.slot.after e1.grown
  go_step text run [r0, r3, top_slot n, ← BitVec.add_assoc]
  refine b.store user code slot mine.2 8 8 rfl (by decide) fun m2 eq2 b e2 text => ?_
  go_step text run [r0, r3, top_slot n, ← BitVec.add_assoc]
  refine b.store user code (slot.after e2.grown) mine.2 16 8 rfl (by decide)
    fun m3 eq3 b e3 text => ?_
  have quiet : readLE m3 (here + 8666000#64) 4 = 0 := (tables.now b.kept.frame).2
  go_step text run [quiet]
  refine ⟨barrier ▸ user.read (tables.barrier.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run [r0, r3, top_slot n, ← BitVec.add_assoc]
  refine b.store user code (slot.after (e2.trans e3).grown) mine.2 0 8 (BitVec.add_zero _).symm
    (by decide) fun m4 eq4 b e4 text => ?_
  have held : readLE m4 (sp + 1056#64) 8 = link := b.kept.holds (1056, 8, link) known
  go_step text run [held]
  refine ⟨b.kept.get user 1048 8 (by decide), b.kept.get user 1056 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩,
    b.forget (fun _ mem => absurd mem List.not_mem_nil), ?_⟩
  have still := ((e2.trans e3).trans e4).read (items.count.after e1.grown).safe
    (.single items.apart.flip)
  exact ⟨still.trans (by rw [eq1]; exact Scan.read_eight _ _ _), header_stored eq2 eq3 eq4⟩

end BtcLean.Impl.ISA.X86.OpCheckSig
