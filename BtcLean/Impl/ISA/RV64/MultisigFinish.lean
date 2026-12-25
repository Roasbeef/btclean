import BtcLean.Impl.ISA.RV64.MultisigFinished
import BtcLean.Impl.ISA.RV64.MultisigParsed
import BtcLean.Impl.ISA.RV64.MultisigPush
import BtcLean.Impl.ISA.RV64.MultisigPushed
import BtcLean.Impl.ISA.RV64.ScriptNumber

/-!
  # btcd's RV64 opcodeCheckMultiSig pushes its answer and returns

  Checked claims:
  * From the end of the walk every run returns without an error. The new top
    item is true if and only if every signature has a key.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {I : Word → Prop}
  {sp keys sigs src ptr : Word} {depth cap left : Nat} {c : Call} {cur : SigParse.Cursor}
  {index e cost : Nat} {flags : Script.Flags} {script code : List UInt8} {start : Memory}
  {recs : List Word} {s : State} {bit : Bool} {l : List (Nat × Word)}

/-- The Script flags never set the bit of NULLFAIL. -/
theorem flagWord_nullfail (flags : Script.Flags) : Spend.flagWord flags &&& 512 = 0 := by
  cases flags
  decide +revert +kernel

/-- Equal wide bytes are equal. -/
private theorem same_byte {a b : BitVec 8} (h : a.zeroExtend 64 = b.zeroExtend 64) : a = b := by
  bv_decide

/-- The item is ready. The opcode stores it and returns. -/
theorem Paused.push
    (h : Paused p H I sp depth c start c.below (c.ops + c.keys.length) cost l s.mem)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (link : l.lookup 0 = some c.back) (outer : l.lookup 600 = some c.outer)
    (pc : s.pc = btcdRV64OpCheckMultiSigBase + 2502) (stack : s.regs 2 = sp)
    (thread : s.regs 27 = c.thread) (self : s.regs 10 = c.vm) (wide : s.regs 7 = 24)
    (item : s.regs 6 = ptr ∧ s.regs 5 = word bit.toNat)
    (holds : if bit then Span p.readable ptr 1 ∧ s.mem ptr = 1 ∧ ¬H.live start ptr ∧
      H.live s.mem ptr else ptr = 0) :
    CheckedArrives p s (Pushed p H I sp depth c start bit cost) := by
  obtain ⟨_, r, m⟩ := s
  dsimp only at h pc stack thread self wide item holds
  subst pc
  have f := h.frame
  have limit := frame.height
  have size := c.items_length
  have seat := env.seat f frame
  obtain ⟨row, lined, -⟩ := env.rows 0 c.dummy rfl
  rw [Nat.add_zero] at row lined
  have seen {b : Word} {n : Nat} (own : Span I b n) : readLE m b n = readLE start b n := f.read own
  obtain ⟨t, path, pc1, sp1, g1, mem1⟩ := pushItem (r := r) (main := c.main) (d := c.below)
    (slots := 1003) seat stack self wide
    ⟨by
      rw [show c.vm + 288 + 0 = c.vm + 288 from BitVec.add_zero _]
      exact (seen (env.fixed.1.field 288 8 (by decide))).trans env.header.1, by
      rw [BitVec.add_assoc]
      exact h.items, by
      rw [BitVec.add_assoc]
      have own := env.fixed.2.1.field 0 8 (by decide)
      rw [show c.vm + 304 + BitVec.ofNat 64 0 = c.vm + 304 from BitVec.add_zero _] at own
      exact (seen own).trans env.header.2⟩
    (by omega) (by decide) env.engine.2.1 env.target lined
    ⟨by decide, env.barrier.1.mono fun _ h => h.1⟩
    ((seen (env.barrier.1.mono fun _ h => h.2)).trans env.barrier.2) env.clear.1 env.clear.2
  obtain ⟨_, r1, m1⟩ := t
  dsimp only at pc1 sp1 g1 mem1
  subst pc1
  rw [item.1, item.2] at mem1
  -- The four stores spare the frame.
  have engineFar (off : Nat) (fits : off + 8 ≤ 648) :
      DisjointRead (c.vm + 296) 8 (sp + word off) 8 := (frame.off_frame f fits (by decide)).flip
  have rowOff : Span (StackArea.Off ⟨sp, depth, 648⟩) (StackPush.slot c.main c.below) 24 :=
    row.mono fun x h => f.off x h.2
  have rowFar (off : Nat) (fits : off + 8 ≤ 648) :
      DisjointRead (StackPush.slot c.main c.below) 24 (sp + word off) 8 :=
    (f.held.apart (off := off) (n := 8) rowOff fits).flip
  have keep (off : Nat) (fits : off + 8 ≤ 648) :
      readLE m1 (sp + word off) 8 = readLE m (sp + word off) 8 := by
    rw [mem1]
    exact (StackPush.framed _ _ _ _ _ _ _ _ _ (rowFar off fits)).trans
      ((engineFar off fits).read_store _ _)
  have code := env.text _ (.head _)
  have seat1 : Seat p sp c.vm m1 := { seat with
    image := fun i hi => by
      rw [mem1]
      have same := StackPush.read (vm := c.vm) (main := c.main) (d := c.below)
        (a := btcdRV64OpCheckMultiSigBase + BitVec.ofNat 64 i) (n := 1)
        (fun j hj => by
          obtain rfl := Nat.lt_one_iff.mp hj
          rw [show btcdRV64OpCheckMultiSigBase + BitVec.ofNat 64 i + BitVec.ofNat 64 0 = _ from
            BitVec.add_zero _]
          exact env.gap _ (code.2.1.2 i hi) (c.vm + 296, 8) (.head _))
        (env.outside.field i 1 (by omega)) m ptr (word bit.toNat) (word bit.toNat)
      rw [ScriptNumber.read_one, ScriptNumber.read_one] at same
      exact (same_byte same).trans (seat.image i hi) }
  obtain ⟨u, tail, pc2, sp2, g2, a0, a1, mem2⟩ := OpCheckSig.returns_arrive (leavePush (r := r1)
    seat1 sp1 (by
      have := (keep 0 (by decide)).trans (h.words.get link)
      rwa [show sp + word 0 = sp from BitVec.add_zero _] at this) frame.even)
  refine ⟨u, path.trans tail, pc2, sp2, g2.trans (g1.trans thread), ?_, ⟨a0, a1⟩, m, ptr,
    { h with words := h.words.pick (q := []) rfl }, mem2.trans mem1, holds⟩
  rw [mem2]
  exact (keep 600 (by decide)).trans (h.words.get outer)

/-- From the end of the walk to the return. -/
theorem Finished.push
    (at_ : Finished p H I sp depth c flags start keys sigs recs src cap code cost left s)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (room : cost + H.charge 1 ≤ H.room start) (makes : GoType.Makes p lib H e) :
    Served p lib (Pushed p H I sp depth c start (left == 0) (cost + H.charge 1)) s := by
  obtain ⟨pc, stack, thread, self, wide, rest, few, h, -, -⟩ := at_
  obtain ⟨_, r, m⟩ := s
  dsimp only at pc stack thread self wide rest h
  subst pc
  have limit := frame.counts
  have seat := env.seat h.frame frame
  by_cases none : left = 0
  · subst none
    refine .block (askTrue (r := r) seat stack rest (by decide))
      fun u ⟨pc1, link1, sp1, g1, a1, mem1⟩ => ?_
    rw [← mem1] at h
    refine h.object env frame makes rfl .one (env.data _ (.tail _ (.tail _ (.tail _ (.head _)))))
      pc1 link1 (by decide) sp1 (g1.trans thread) a1 room
      fun r2 m2 sp2 g2 h2 read write _ free live _ _ => ?_
    have own : GoOwned p H ⟨sp, depth, 648⟩ I (r2 10) 1 m2 :=
      GoOwned.fresh h.frame read write free live
    have writes : Changes [(r2 10, 1)] m2 (storeLE 1 m2 (r2 10) 1) :=
      .store (off := 0) (width := 1) (.head _) (by decide) (by simp) _ _
    have spent : GoSpent H sp [(r2 10, 1)] 0 m2 (storeLE 1 m2 (r2 10) 1) :=
      GoSpent.store (a := ⟨sp, depth, 648⟩) own (.head _) writes
    have far (off : Nat) (fits : off + 8 ≤ 648) : DisjointRead (r2 10) 1 (sp + word off) 8 :=
      GoHeap.free_apart free ((h.frame.slot (off := off) (k := 8) fits).mono
        fun _ safe => safe.live)
    have engine (off : Nat) (fits : off + 8 ≤ 440) :
        DisjointRead (r2 10) 1 (c.vm + BitVec.ofNat 64 off) 8 :=
      (GoHeap.free_apart free (h.engine.mono fun _ safe => safe.live)).field off 8 fits
    have next := h2.spent (q := walkWords c keys sigs src cap code.length) spent
      (fun x mem q one => by
        obtain rfl := List.mem_singleton.mp one
        exact own.apart x mem)
      (fun q mem => (writes.read (.single (far q.1 (by
        fin_cases mem <;> exact Nat.le_of_ble_eq_true rfl)))).trans (h2.words q mem))
      ((writes.read (.single (engine 296 (by decide)))).trans h2.items)
      ((writes.read (.single (engine 376 (by decide)))).trans h2.count)
    rw [Nat.add_zero] at next
    refine .block (trueItem (r := r2) (cell := r2 10) (env.seat h2.frame frame) sp2 rfl
      ((writes.read (.single (far 640 (by decide)))).trans (h2.words.get (off := 640) rfl))
      (by simpa [word] using write.2 0 (by decide)))
      fun u ⟨pc3, sp3, g3, self3, wide3, a5, a6, mem3⟩ => ?_
    rw [← mem3] at next
    refine .block (next.push (bit := true) env frame rfl rfl pc3 sp3 (g3.trans g2) self3 wide3
      ⟨a6, a5⟩ ⟨read, ?_, ?_, ?_⟩) fun v done => .done done
    · rw [mem3]
      simp [storeLE]
    · exact fun used => free 0 (by decide) (by simpa [word] using h.grown.live _ used)
    rw [mem3]
    exact spent.grown.live _ (by simpa [word] using live 0 (by decide))
  have some : (left == 0) = false := beq_eq_false_iff_ne.mpr none
  rw [some]
  refine .block (falseItem (r := r) seat stack self wide rest
    (by rw [word_int (by omega)]; omega) (env.flags_now h.frame) (flagWord_nullfail flags))
    fun u ⟨pc1, sp1, g1, self1, wide1, a5, a6, mem1⟩ => ?_
  rw [← mem1] at h
  exact .block ((h.raise (Nat.le_add_right _ (H.charge 1))).push env frame rfl rfl pc1 sp1
    (g1.trans thread) self1 wide1 ⟨a6, a5⟩ (bit := false) rfl) fun v done => .done done

end BtcLean.Impl.ISA.RV64.Multisig
