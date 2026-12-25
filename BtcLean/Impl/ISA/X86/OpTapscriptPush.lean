import BtcLean.Impl.ISA.X86.OpCheckSigAnswer

/-!
  # The answer false of btcd's CHECKSIG in tapscript on x86-64

  In tapscript only an empty signature gives the answer false. The opcode then
  pushes an empty item at a place of its own. The slice of this item points to
  the zero base of the Go runtime, and its length and capacity are zero.

  Checked claims:
  * The opcode stores the slice in the slot of the removed signature, lengthens
    the stack by one and returns nil.
-/

namespace BtcLean.Impl.ISA.X86.OpTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpCheckSig
open BtcLean.Impl.ISA.X86.Pop (top_slot)
open BtcLean.Impl.ISA.X86.SigParse (Args)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link main : Word} {depth n cap cost : Nat}
  {I : Word → Prop} {start first : Memory} {s : State} {q : Args} {rs : List (Word × Nat)}
  {l : Fields}

/-- For an empty signature the opcode stores an empty slice and returns nil. -/
theorem pushEmpty (b : Stage p H layout rs sp g depth I start first l cost s.mem)
    (known : (1056, 8, link) ∈ l) (code : Linked p I start (here, btcdAMD64OpcodeCheckSig))
    (user : Canonical p) (canonical : link.toNat < 2 ^ 47) (tables : Opcodes p I start)
    (run : Runs (here + 956) sp g s) (r9 : s.regs 9 = q.vm)
    (items : Items p H ⟨sp, depth, layout.top⟩ I s.mem q.vm main n cap)
    (count : readLE s.mem (q.vm + 296) 8 = word n)
    (mine : (q.vm + 296, 8) ∈ rs ∧ (main + word (24 * n), 24) ∈ rs) :
    CheckedArrives p s fun u => Runs link (sp + word 1064) g u ∧ u.regs 0 = 0 ∧ u.regs 3 = 0 ∧
      Stage p H layout rs sp g depth I start first [] cost u.mem ∧
      readLE u.mem (q.vm + 296) 8 = word (n + 1) ∧
      ∃ ptr, SliceAt u.mem (main + word (24 * n)) ptr 0 0 := by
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
  go_step text run [r9]
  refine b.store user code items.count mine.1 0 8 (BitVec.add_zero _).symm (by decide)
    fun m1 eq1 b e1 text => ?_
  have slot := items.slot.after e1.grown
  go_step text run [top_slot n, ← BitVec.add_assoc]
  refine b.store user code slot mine.2 8 8 rfl (by decide) fun m2 eq2 b e2 text => ?_
  go_step text run [top_slot n, ← BitVec.add_assoc]
  refine b.store user code (slot.after e2.grown) mine.2 16 8 rfl (by decide)
    fun m3 eq3 b e3 text => ?_
  have quiet : readLE m3 (here + 8666000#64) 4 = 0 := (tables.now b.kept.frame).2
  go_step text run [quiet]
  refine ⟨barrier ▸ user.read (tables.barrier.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run [top_slot n, ← BitVec.add_assoc]
  refine b.store user code (slot.after (e2.trans e3).grown) mine.2 0 8 (BitVec.add_zero _).symm
    (by decide) fun m4 eq4 b e4 text => ?_
  have held : readLE m4 (sp + 1056#64) 8 = link := b.kept.holds (1056, 8, link) known
  go_step text run [held]
  refine ⟨b.kept.get user 1048 8 (by decide), b.kept.get user 1056 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩,
    b.forget (fun _ mem => absurd mem List.not_mem_nil), ?_⟩
  have still := ((e2.trans e3).trans e4).read (items.count.after e1.grown).safe
    (.single items.apart.flip)
  exact ⟨still.trans (by rw [eq1]; exact Scan.read_eight _ _ _), _, header_stored eq2 eq3 eq4⟩

end BtcLean.Impl.ISA.X86.OpTapscript
