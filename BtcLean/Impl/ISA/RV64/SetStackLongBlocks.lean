import BtcLean.Impl.ISA.RV64.SetStackLongEntry
import BtcLean.Impl.ISA.RV64.SetStackLongTable

/-!
  # The loop of setStack on RV64

  setStack appends the headers of an array to the stack. If the table of the
  stack is full, it asks growslice for a longer one.

  Checked claims:
  * A pass loads the next header and compares the length with the capacity.
  * With a full table it saves the header in the frame and calls growslice.
  * After the call it stores the address and the capacity of the new table in the
    stack, and it loads the header again.
  * It then appends the header to the table, also if the table is new.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Refill

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64.Method.Nip (below_slot)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The registers for the row that a pass appends: the table, the new length and the header. -/
def Next (main ptr len room : Word) (i : Nat) (r : Nat → Word) : Prop :=
  r 9 = 24 ∧ r 10 = main ∧ r 11 = word (i + 1) ∧ r 17 = ptr ∧ r 18 = len ∧ r 15 = room

/-- The words of the frame during the call of growslice: the header and its index, and the words
that the routine saved before. -/
abbrev spilled (ptr len room : Word) (i : Nat) (l : Segwit.Fields) : Segwit.Fields :=
  (88, 8, len) :: (96, 8, room) :: (80, 8, word i) :: (104, 8, ptr) :: l

variable {p : Permissions} {H : GoHeap} {sp g link st src main new ptr len room : Word}
  {depth cost n i cap : Nat} {I : Word → Prop} {start first : Memory} {s : State}
  {l : Segwit.Fields} {rs : List (Word × Nat)}

/-- A pass loads the header `i` of the array. With a free row it goes on to the append, else it
turns to the call of growslice. -/
theorem looks (b : Stage p H layout rs sp g depth I start first l cost s.mem)
    (t : Tabled p H ⟨sp, depth, layout.top⟩ I first rs st main cap s.mem)
    (code : Linked p I start (here, btcdRV64SetStack)) (run : Runs (here + 70) sp g s)
    (held : Held st src n i s.regs) (lt : i < n) (small : n < 2 ^ 31) (few : cap < 2 ^ 31)
    (count : readLE s.mem (st + 8) 8 = word i)
    (read : Span p.readable (slot src i) 24) (lined : src.toNat % 8 = 0) :
    CheckedArrives p s fun u => Runs (if i < cap then here + 188 else here + 112) sp g u ∧
      Held st src n i u.regs ∧ u.regs 12 = word cap ∧
      Next main (readLE s.mem (slot src i) 8) (readLE s.mem (slot src i + 8) 8)
        (readLE s.mem (slot src i + 16) 8) i u.regs ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have ⟨load0, load8, load16⟩ := t.loads
  have even : (slot src i).toNat % 8 = 0 := lined_add lined (by omega)
  have at_ : word (24 * i) + src = slot src i := BitVec.add_comm _ _
  have at8 : word (24 * i) + (src + 8) = slot src i + 8 := by rw [slot, word]; bv_omega
  have at16 : word (24 * i) + (src + 16) = slot src i + 16 := by rw [slot, word]; bv_omega
  refine from_pc run.pc ?_
  rv_step text run [held.1, held.2.2.2]
  rw [ite_eq_right (by
    rw [word, word, BitVec.toInt_eq_toNat_of_lt, BitVec.toInt_eq_toNat_of_lt,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat] <;> (try rw [BitVec.toNat_ofNat]) <;> simp <;> omega)]
  rv_step text run [held.2.1, held.2.2.1, held.2.2.2, t.words.1, t.words.2, count, times_24, by_24,
    next_count, at_, at8, at16]
  have part (off : Nat) (two : off % 8 = 0) (fits : off + 8 ≤ 24) :
      DataAccess p.readable (slot src i + word off) 8 :=
    ⟨lined_add even two, read.field off 8 fits⟩
  have branch : (if decide ((word (i + 1)).toNat ≤ (word cap).toNat) = true then here + 188#64
      else here + 112#64) = if i < cap then here + 188 else here + 112 := by
    have one : (word (i + 1)).toNat = i + 1 := Nat.mod_eq_of_lt (by omega)
    have two : (word cap).toNat = cap := Nat.mod_eq_of_lt (by omega)
    rw [one, two]
    by_cases free : i < cap
    · rw [ite_eq_left (decide_eq_true (Nat.succ_le_of_lt free)), ite_eq_left free]
      rfl
    · rw [ite_eq_right (by simpa using free), ite_eq_right free]
      rfl
  rw [branch]
  refine ⟨load8, by simpa using part 0 rfl (by decide), part 8 rfl (by decide),
    part 16 rfl (by decide), load0, load16, _, .refl, ⟨rfl, run.stack, run.thread⟩, held, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The routine saves the header and its index and calls growslice. -/
theorem asks (b : Stage p H layout rs sp g depth I start first (saved st src link n) cost s.mem)
    (code : Linked p I start (here, btcdRV64SetStack)) (run : Runs (here + 112) sp g s)
    (held : Held st src n i s.regs) (full : s.regs 12 = word i)
    (next : Next main ptr len room i s.regs) :
    CheckedArrives p s fun u => ∃ m,
      Stage p H layout rs sp g depth I start first (spilled ptr len room i (saved st src link n))
        cost m ∧
      Kept p H layout sp g depth I start s.mem (spilled ptr len room i (saved st src link n)) 0 m ∧
      Enters btcdRV64GrowSliceTrampolineBase (here + 134) sp g m u ∧ u.regs 10 = main ∧
      (u.regs 11 = word (i + 1) ∧ u.regs 12 = word i ∧ u.regs 13 = 1) ∧
      u.regs 14 = btcdRV64ByteSliceTypeBase := by
  obtain ⟨-, r10, r11, r17, r18, r15⟩ := next
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [r17]
  rv_put code h text 104 ptr rfl
  rv_step text run [held.2.2.2]
  rv_put code h text 80 (word i) rfl
  rv_step text run [r15]
  rv_put code h text 96 room rfl
  rv_step text run [r18]
  rv_put code h text 88 len rfl
  rv_step text run [r10, r11, full]
  exact ⟨_, .refl, _, b.turn h, h, ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩,
    r10, ⟨r11, full, rfl⟩,
    show here + 1901112#64 = btcdRV64ByteSliceTypeBase by decide⟩

/-- After the call the routine stores the new table in the stack and loads the header again. -/
theorem renews (b : Stage p H layout rs sp g depth I start first
      (spilled ptr len room i (saved st src link n)) cost s.mem)
    (code : Linked p I start (here, btcdRV64SetStack)) (quiet : Quiet p I start)
    (run : Runs (here + 134) sp g s) (r10 : s.regs 10 = new) (r11 : s.regs 11 = word (i + 1))
    (r12 : s.regs 12 = word cap)
    (header : GoOwned p H ⟨sp, depth, layout.top⟩ I st 24 s.mem) (lined : st.toNat % 8 = 0)
    (mine : (st, 24) ∈ rs) :
    CheckedArrives p s fun u => Runs (here + 188) sp g u ∧ Held st src n i u.regs ∧
      Next new ptr len room i u.regs ∧
      Stage p H layout rs sp g depth I start first (saved st src link n) cost u.mem ∧
      (readLE u.mem st 8 = new ∧ readLE u.mem (st + 16) 8 = word cap ∧
        readLE u.mem (st + 8) 8 = readLE s.mem (st + 8) 8) ∧
      GoSpent H sp [(st, 24)] 0 s.mem u.mem := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have h := b.kept
  have w120 := rv_known% h 120 8 st
  have flag : here + 8206584#64 = btcdRV64Barrier := by decide
  refine from_pc run.pc ?_
  rv_step text run [w120, r12]
  refine ⟨h.load 120 (by decide) rfl, ?_⟩
  refine b.poke code header ⟨_, mine, .refl _⟩ 16 rfl (by decide) (lined_add lined (by decide))
    fun m1 eq1 b e1 text => ?_
  rv_step text run []
  simp only [BitVec.reduceNeg, BitVec.reduceAdd, flag, quiet.now b.kept.frame]
  rw [ite_eq_left (by decide)]
  refine ⟨⟨by decide, quiet.1.mono fun _ r => r.1⟩, ?_⟩
  rv_step text run [r10]
  refine b.poke code (header.after e1.grown) ⟨_, mine, .refl _⟩ 0 (BitVec.add_zero _).symm
    (by decide) lined fun m2 eq2 b e2 text => ?_
  have h := b.kept
  have w136 := rv_known% h 136 8 (word n)
  have w128 := rv_known% h 128 8 src
  have w120 := rv_known% h 120 8 st
  have w80 := rv_known% h 80 8 (word i)
  have w96 := rv_known% h 96 8 room
  have w104 := rv_known% h 104 8 ptr
  have w88 := rv_known% h 88 8 len
  rv_step text 188 run [w136, w128, w120, w80, w96, w104, w88]
  have away (off : Nat) (order : off + 8 ≤ 16 ∨ 24 ≤ off) (fits : off + 8 ≤ 24) :
      DisjointRead (st + word 16) 8 (st + word off) 8 :=
    ScriptStack.parts_apart st order (by omega)
  have away0 (off : Nat) (order : 8 ≤ off) (fits : off + 8 ≤ 24) :
      DisjointRead st 8 (st + word off) 8 := by
    have := ScriptStack.parts_apart st (i := off) (j := 0) (n := 8) (k := 8) (.inr (by omega))
      (by omega)
    rwa [show st + word 0 = st from BitVec.add_zero st] at this
  refine ⟨h.load 136 (by decide) rfl, h.load 120 (by decide) rfl, h.load 128 (by decide) rfl,
    h.load 80 (by decide) rfl, h.load 96 (by decide) rfl, h.load 104 (by decide) rfl,
    h.load 88 (by decide) rfl, _, .refl, ⟨rfl, run.stack, run.thread⟩, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨rfl, r10, r11, rfl, rfl, rfl⟩,
    b.forget fun q mem => .tail _ (.tail _ (.tail _ (.tail _ mem))),
    ⟨?_, ?_, ?_⟩, e1.trans e2⟩
  · rw [eq2]
    exact Scan.read_eight _ _ _
  · rw [eq2]
    refine ((away0 16 (by decide) (by decide)).read_store _ _).trans ?_
    rw [eq1]
    exact Scan.read_eight _ _ _
  · rw [eq2]
    refine ((away0 8 (by decide) (by decide)).read_store _ _).trans ?_
    rw [eq1]
    exact (away 8 (.inl (by decide)) (by decide)).read_store _ _

/-- The second half of a pass appends the header to the table, also if the table is new. -/
theorem appends (b : Stage p H layout rs sp g depth I start first l cost s.mem)
    (t : Tabled p H ⟨sp, depth, layout.top⟩ I first rs st main cap s.mem)
    (code : Linked p I start (here, btcdRV64SetStack)) (quiet : Quiet p I start)
    (run : Runs (here + 188) sp g s) (held : Held st src n i s.regs)
    (next : Next main ptr len room i s.regs) (mine : (st, 24) ∈ rs) (free : i < cap) :
    CheckedArrives p s fun u => Runs (here + 70) sp g u ∧ Held st src n (i + 1) u.regs ∧
      Stage p H layout rs sp g depth I start first l cost u.mem ∧
      Tabled p H ⟨sp, depth, layout.top⟩ I first rs st main cap u.mem ∧
      readLE u.mem (st + 8) 8 = word (i + 1) ∧
      (readLE u.mem (slot main i) 8 = ptr ∧ readLE u.mem (slot main i + 8) 8 = len ∧
        readLE u.mem (slot main i + 16) 8 = room) ∧
      GoSpent H sp [(st + 8, 8), (slot main i, 24)] 0 s.mem u.mem := by
  obtain ⟨r9, r10, r11, r17, r18, r15⟩ := next
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have flag : here + 8206584#64 = btcdRV64Barrier := by decide
  have low := below_slot main i
  have even : (slot main i).toNat % 8 = 0 := lined_add t.lined.2 (by omega)
  have at_ (off : Nat) : slot main i + word off = main + word (24 * i + off) := by
    rw [slot, BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add]
  refine from_pc run.pc ?_
  rv_step text run [held.2.1, r11]
  refine b.poke code t.header ⟨_, mine, .refl _⟩ 8 rfl (by decide)
    (lined_add t.lined.1 (by decide)) fun m1 eq1 b e1 text => ?_
  have own := t.table.after e1.grown
  rv_step text run [r9, r10, r11, r18, times_24, by_24, low]
  refine b.fill code own t.place (24 * i + 8) (at_ 8) (by omega) (lined_add even (by decide))
    fun m2 eq2 b e2 text => ?_
  rv_step text run [r9, r10, r11, r15, times_24, by_24, low]
  refine b.fill code (own.after e2.grown) t.place (24 * i + 16) (at_ 16) (by omega)
    (lined_add even (by decide)) fun m3 eq3 b e3 text => ?_
  rv_step text run []
  simp only [BitVec.reduceNeg, BitVec.reduceAdd, flag, quiet.now b.kept.frame]
  rw [ite_eq_left (by decide)]
  refine ⟨⟨by decide, quiet.1.mono fun _ r => r.1⟩, ?_⟩
  rv_step text run [r9, r10, r11, r17, times_24, by_24, low]
  refine b.fill code ((own.after e2.grown).after e3.grown) t.place (24 * i) (at_ 0) (by omega)
    (lined_add even (by decide)) fun m4 eq4 b e4 text => ?_
  rv_step text 70 run [held.2.2.2, next_count]
  have at0 : slot main i + word 0 = slot main i := BitVec.add_zero _
  rw [show slot main i + (word 0 + 16) = slot main i + word 16 from rfl] at eq3
  have writes : Changes [(st + 8, 8), (slot main i, 24)] s.mem m4 := by
    have one : (st + 8, 8) ∈ [(st + 8, 8), (slot main i, 24)] := .head _
    have mem : (slot main i, 24) ∈ [(st + 8, 8), (slot main i, 24)] := .tail _ (.head _)
    rw [eq4, eq3, eq2, eq1]
    exact ((Changes.store (off := 0) one (show 0 + 8 ≤ 8 from le_rfl) (BitVec.add_zero _).symm _
      _).trans
      (.store (off := 8) mem (show 8 + 8 ≤ 24 by decide) rfl _ _)).trans
        ((Changes.store (off := 16) mem (show 16 + 8 ≤ 24 by decide) rfl _ _).trans
          (.store (off := 0) mem (show 0 + 8 ≤ 24 by decide) rfl _ _))
  have length : GoOwned p H ⟨sp, depth, layout.top⟩ I (st + 8) 8 s.mem :=
    t.header.piece 8 8 (by decide)
  have row : GoOwned p H ⟨sp, depth, layout.top⟩ I (slot main i) 24 s.mem :=
    t.table.piece (24 * i) 24 (by omega)
  have spent : GoSpent H sp [(st + 8, 8), (slot main i, 24)] 0 s.mem m4 :=
    .writes writes fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      exacts [length, row]
  have clear (off : Nat) (order : off + 8 ≤ 8 ∨ 16 ≤ off) (fits : off + 8 ≤ 24) :
      Clear [(st + 8, 8), (slot main i, 24)] (st + word off) 8 := fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ScriptStack.parts_apart st (j := 8) order (by omega)
    · exact (t.apart.field (24 * i) 24 (by omega)).flip.field off 8 fits
  have first := spent.read (t.header.safe.field 0 8 (by decide)) (clear 0 (.inl le_rfl) (by decide))
  rw [show st + BitVec.ofNat 64 0 = st from BitVec.add_zero st] at first
  have last := spent.read (t.header.safe.field 16 8 (by decide))
    (clear 16 (.inr le_rfl) (by decide))
  refine ⟨_, .refl, ⟨rfl, run.stack, run.thread⟩, ⟨held.1, held.2.1, held.2.2.1, rfl⟩, b,
    t.after spent.grown first last, ?_, ⟨?_, ?_, ?_⟩, spent⟩
  · have apart (off : Nat) (fits : off + 8 ≤ 24) :
        DisjointRead (slot main i + word off) 8 (st + 8) 8 :=
      ((t.apart.field (24 * i) 24 (by omega)).flip.field 8 8 (by decide)).storeField off 8 fits
    dsimp only
    rw [eq4, eq3, eq2, eq1, (apart 0 (by decide)).read_store, (apart 16 (by decide)).read_store,
      (apart 8 (by decide)).read_store]
    exact Scan.read_eight _ _ _
  · dsimp only
    rw [eq4, at0]
    exact Scan.read_eight _ _ _
  · dsimp only
    rw [eq4, eq3, eq2]
    exact ((ScriptStack.parts_apart (slot main i) (i := 8) (j := 0) (.inr (by decide))
      (by decide)).read_store _ _).trans (((ScriptStack.parts_apart (slot main i) (i := 8) (j := 16)
        (.inl (by decide)) (by decide)).read_store _ _).trans (Scan.read_eight _ _ _))
  · dsimp only
    rw [eq4, eq3]
    exact ((ScriptStack.parts_apart (slot main i) (i := 16) (j := 0) (.inr (by decide))
      (by decide)).read_store _ _).trans (Scan.read_eight _ _ _)

end BtcLean.Impl.ISA.RV64.Method.Refill
