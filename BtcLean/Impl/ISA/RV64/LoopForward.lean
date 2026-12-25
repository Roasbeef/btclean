import BtcLean.Impl.ISA.RV64.LoopClear
import BtcLean.Impl.ISA.RV64.LoopTail

/-!
  # The default case at the end of a script on RV64

  In the default case Step clears the altstack and goes to the next script of
  the list.

  Checked claims:
  * Step returns nil. Either the engine has the next script, on the stack that
    the last one left, or no script is left and the engine is done.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

/-- Step returned nil after a script. The word `link` is the return address of the
loop, and `back` is that of Step. -/
structure Switched (j : Job) (w : Turn) (back link : Word) (S : Scripts) (i : Nat) (words :
    List (Word × Nat)) (m : Memory) (t : State) : Prop where
  /-- The return address. -/
  pc : t.pc = back &&& ~~~1
  /-- The stack pointer. -/
  stack : t.regs 2 = w.a.sp
  /-- The goroutine. -/
  thread : t.regs 27 = w.g
  /-- Whether the engine is done, and no error. -/
  reply : t.regs 10 = (if i < j.pl.count then 0 else 1) ∧ t.regs 11 = 0
  /-- The frame of the loop. -/
  hold : Holding link j.pl.vm w.a.sp t.mem
  /-- The changes. -/
  spent : GoSpent j.H w.a.sp words (j.H.charge 24) m t.mem
  /-- The index of the script. -/
  index : readLE t.mem (j.pl.vm + 152) 8 = word i
  /-- The altstack is empty, no opcode is counted, and no OP_CODESEPARATOR was
  executed. -/
  zeros : readLE t.mem (j.pl.vm + 328) 8 = 0 ∧ readLE t.mem (j.pl.vm + 376) 8 = 0 ∧
    readLE t.mem (j.pl.vm + 168) 8 = 0
  /-- The tokenizer is before the first opcode. -/
  token : i < j.pl.count → TokenAt j.pl.vm (S i).2.1 (S i).1.length (S i).2.2 0 t.mem ∧
    readLE t.mem (j.pl.vm + 208) 4 = 0xffffffff

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {r : Nat → Word}
  {link back : Word} {S : Scripts}

/-- The frames at the end of a script. -/
theorem _root_.BtcLean.Impl.ISA.Loop.Ready.frames (h : Ready (j.under 256) w m)
    (top : 40 ≤ w.a.top) (code : StepCode j.p w.I m) : Frames j.p j.H w.a w.g w.I j.pl.vm m where
  frame := h.frame
  area := ⟨by have : j.need + 256 ≤ w.a.depth := h.area.1; omega, top⟩
  step := code.step
  barrier := code.barrier
  engine := ⟨h.holds.engine.read, h.holds.engine.write, h.holds.engine.lined.1⟩
  off := h.holds.engine_off h.frame

/-- The two indices of the engine belong to words that only the loop writes. -/
theorem _root_.BtcLean.Impl.ISA.Loop.Ready.index_own (h : Ready j w m) :
    GoOwned j.p j.H w.a w.I (j.pl.vm + 152) 8 m ∧ GoOwned j.p j.H w.a w.I (j.pl.vm + 160) 8 m := by
  have whole := h.holds.still (j.pl.vm + 128, 40) (.head _)
  have one := owned_part whole (off := 24) (k := 8) (show 24 + 8 ≤ 40 by decide)
  have two := owned_part whole (off := 32) (k := 8) (show 32 + 8 ≤ 40 by decide)
  rw [BitVec.add_assoc] at one two
  exact ⟨one, two⟩

/-- The engine's records of the runtime lie outside of an object that the loop
owns. -/
theorem owned_free {p : Permissions} {H : GoHeap} {a : StackArea} {I : Word → Prop} {o x : Word}
    {n : Nat} (own : GoOwned p H a I o n m) (mine : H.records x) : n ≤ (x - o).toNat := by
  by_contra! inside
  have bad := (own.safe.2 _ inside).user
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
  exact bad mine

/-- Changes of the engine and of one part of Step's frame keep the saved words of
the two frames. -/
theorem Frames.words {p : Permissions} {H : GoHeap} {a : StackArea} {g vm : Word}
    {I : Word → Prop} {rs : List (Word × Nat)} (h : Frames p H a g I vm m)
    (c : Changes ((a.sp - word 136, 88) :: rs) m heap)
    (inner : ∀ q ∈ rs, ∃ off, q.1 = vm + word off ∧ off + q.2 ≤ 440)
    (keeps : Keeps back vm a.sp m) (hold : Holding link vm a.sp m) :
    Keeps back vm a.sp heap ∧ Holding link vm a.sp heap := by
  have at_ (off : Nat) (away : off + 8 ≤ 120 ∨ 208 ≤ off) (fits : off + 8 ≤ 296) :
      readLE heap (a.sp - word 256 + word off) 8 = readLE m (a.sp - word 256 + word off) 8 :=
    c.read fun q mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · have := ScriptStack.parts_apart (a.sp - word 256) (i := off) (n := 8) (j := 120) (k := 88)
          away (by omega)
        rwa [show a.sp - word 256 + word 120 = a.sp - word 136 by
          rw [word, word, word]; bv_omega] at this
      · obtain ⟨o, eq, le⟩ := inner q mem
        rw [eq]
        exact (h.apart.storeField o q.2 le).field off 8 fits
  have up (off : Nat) : a.sp - word 256 + word (256 + off) = a.sp + word off := by
    rw [word, word, word, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have zero (x : Word) : x + word 0 = x := BitVec.add_zero x
  have k0 := at_ 0 (by decide) (by decide)
  have h0 := at_ (256 + 0) (by decide) (by decide)
  have h32 := at_ (256 + 32) (by decide) (by decide)
  rw [zero] at k0
  rw [up, zero] at h0
  rw [up] at h32
  exact ⟨⟨k0.trans keeps.1, (at_ 248 (by decide) (by decide)).trans keeps.2.1,
    (at_ 264 (by decide) (by decide)).trans keeps.2.2⟩, h0.trans hold.1, h32.trans hold.2⟩

/-- The loop owns the words that change in the default case. -/
theorem _root_.BtcLean.Impl.ISA.Loop.Ready.advance_own (h : Ready j w m) :
    ∀ q ∈ advanceWords j.pl, GoOwned j.p j.H w.a w.I q.1 q.2 m := by
  intro q mem
  simp only [advanceWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · have := owned_part (h.holds.still (j.pl.vm + 128, 40) (.head _)) (off := 24) (k := 16)
      (show 24 + 16 ≤ 40 by decide)
    rwa [BitVec.add_assoc] at this
  · exact h.holds.still (j.pl.vm + 176, 112) (.tail _ (.head _))
  · exact h.holds.owned _ (List.mem_of_getElem? (i := 0) rfl)
  · exact h.holds.owned _ (List.mem_of_getElem? (i := 2) rfl)
  · exact h.holds.owned _ (List.mem_of_getElem? (i := 4) rfl)
  · exact h.holds.owned _ (List.mem_of_getElem? (i := 6) rfl)

/-- Clearing the altstack keeps the inputs, the list of scripts with the index,
and the witness program. -/
theorem _root_.BtcLean.Impl.ISA.Loop.Ready.alt_kept {cost : Nat} (h : Ready j w m)
    (spent : GoSpent j.H w.a.sp (altWords j.pl) cost m heap) :
    (∀ x, w.I x → heap x = m x) ∧ (∀ x, Hits (j.pl.vm + 128, 40) x → heap x = m x) ∧
      ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x := by
  have fits := h.holds.engine.read.1
  have wide : GoSpent j.H w.a.sp (advanceWords j.pl) cost m heap := spent.wider (fun q mem => by
    simp only [altWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [advanceWords]) le_rfl
  refine ⟨(h.stretch (turn_spent (advance_turn wide))).1, ?_, (h.turn_kept (advance_turn wide)).2⟩
  refine h.kept_apart spent (.inl (.head _)) fun q mem => ?_
  simp only [altWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact field_apart fits 128 40 328 8 (by decide) (by decide)
  · exact h.holds.clear _ (.head _) _ (List.mem_of_getElem? (i := 6) rfl)

/-- The default case, from the return of DropN to the return of Step. -/
theorem advances_all (h : Ready (j.under 256) w m) (top : 40 ≤ w.a.top)
    (code : StepCode j.p w.I m) (few : j.pl.count < 2 ^ 61)
    (kind : Stepping.Default j.pl.index (readLE m (j.pl.vm + 82) 1) (readLE m (j.pl.vm + 392) 8))
    (version : readLE m (j.pl.vm + 80) 2 = 0)
    (entry : ∀ i, j.pl.index < i → i < j.pl.count →
      ScriptAt j.p w.I m j.pl.table i (S i).2.1 (S i).2.2 (S i).1)
    (spent : GoSpent j.H w.a.sp (altWords j.pl) (j.H.charge 24) m heap)
    (none : readLE heap (j.pl.vm + 328) 8 = 0) (stack : r 2 = w.a.sp - word 256)
    (thread : r 27 = w.g) (keeps : Keeps back j.pl.vm w.a.sp heap)
    (hold : Holding link j.pl.vm w.a.sp heap) :
    CheckedArrives j.p ⟨btcdRV64EngineStepBase + word 292, r, heap⟩
      (Switched j w back link S (nextIndex S (j.pl.index + 1) j.pl.count) (advanceWords j.pl)
        m) := by
  have own : ∀ q ∈ advanceWords j.pl, GoOwned j.p j.H w.a w.I q.1 q.2 m :=
    fun q mem => h.advance_own q mem
  have own' : ∀ q ∈ advanceWords j.pl, GoOwned j.p j.H w.a w.I q.1 q.2 heap :=
    fun q mem => (own q mem).after spent.grown
  have index_own : GoOwned j.p j.H w.a w.I (j.pl.vm + 152) 8 heap ∧
      GoOwned j.p j.H w.a w.I (j.pl.vm + 160) 8 heap :=
    ⟨h.index_own.1.after spent.grown, h.index_own.2.after spent.grown⟩
  have sub : ∀ q ∈ altWords j.pl, q ∈ advanceWords j.pl := fun q mem => by
    simp only [altWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [advanceWords]
  have h0 := (h.frames top code).after spent fun x mem q one => (own q (sub q one)).apart x mem
  obtain ⟨read, write, align⟩ := h0.spans
  have e : Engine j.p w.I j.ctx j.pl m := h.holds.engine
  obtain ⟨same, list, program⟩ : (∀ x, w.I x → heap x = m x) ∧
      (∀ x, Hits (j.pl.vm + 128, 40) x → heap x = m x) ∧
      ∀ x, Hits (j.pl.vm + 384, 48) x → heap x = m x := h.alt_kept spent
  have part {off n : Nat} (add k : Nat) (kept : ∀ x, Hits (j.pl.vm + word off, n) x → heap x = m x)
      (fits : off + n ≤ 440) (inner : add + k ≤ n) :
      readLE heap (j.pl.vm + word (off + add)) k = readLE m (j.pl.vm + word (off + add)) k := by
    have := read_part kept (e.read.field off n fits).1 inner
    rwa [BitVec.add_assoc, word, ← BitVec.ofNat_add] at this
  have fixed (off k : Nat) (fits : off + k ≤ 128) :
      readLE heap (j.pl.vm + word off) k = readLE m (j.pl.vm + word off) k :=
    Taproot.read_kept same ((e.fixed (j.pl.vm, 128) (.head _)).field off k fits)
  -- Step resets two numbers.
  obtain ⟨⟨_, r1, m1⟩, path, pc1, sp1, g1, self1, mem1⟩ := Execute.ignoreDrop h0.step.2.2
    h0.step.1 (codeAway h0.engine.2.1 h0.step.1.2) read align h0.engine.2.1 h0.engine.2.2 stack
    keeps.2.2
  dsimp only at pc1 sp1 g1 self1 mem1
  subst pc1
  have own376 := own' (j.pl.vm + 376, 8) (by simp [advanceWords])
  have resets : Changes [(j.pl.vm + 376, 8), (j.pl.vm + 160, 8)] heap m1 := by
    rw [mem1]
    exact .trans (.store (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm _ _)
      (.store (off := 0) (.tail _ (.head _)) (by decide) (BitVec.add_zero _).symm _ _)
  have free : ∀ x, w.I x → Outside [(j.pl.vm + 376, 8), (j.pl.vm + 160, 8)] x :=
    fun x mem q one => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl
      · exact own376.apart x mem
      · exact index_own.2.apart x mem
  have reset : GoSpent j.H w.a.sp [(j.pl.vm + 376, 8), (j.pl.vm + 160, 8)] 0 heap m1 := by
    refine .changed (k := 136) (n := 88) h0.frame (resets.mono fun q mem => .tail _ mem)
      (by have := h0.area.1; omega) (by decide) fun x mine q one => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact owned_free own376 mine
    · exact owned_free index_own.2 mine
  have h1 := h0.after reset free
  obtain ⟨keeps1, hold1⟩ := h0.words (resets.mono fun q mem => .tail _ mem) (fun q mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨376, rfl, show 376 + 8 ≤ 440 by decide⟩
    · exact ⟨160, rfl, show 160 + 8 ≤ 440 by decide⟩) keeps hold
  have fields (off l : Nat) (fits : off + l ≤ 440)
      (away : off + l ≤ 160 ∨ 168 ≤ off ∧ off + l ≤ 376 ∨ 384 ≤ off) :
      readLE m1 (j.pl.vm + word off) l = readLE heap (j.pl.vm + word off) l :=
    resets.read fun q mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact fields_apart j.pl.vm (i := off) (n := l) (j := 376) (k := 8) (by omega) (by omega)
      · exact fields_apart j.pl.vm (i := off) (n := l) (j := 160) (k := 8) (by omega) (by omega)
  have index : readLE m1 (j.pl.vm + 152) 8 = word j.pl.index :=
    (fields 152 8 (by decide) (by decide)).trans ((part (off := 128) 24 8 list (by decide)
      (by decide)).trans e.index.1)
  have count : readLE m1 (j.pl.vm + 136) 8 = word j.pl.count :=
    (fields 136 8 (by decide) (by decide)).trans ((part (off := 128) 8 8 list (by decide)
      (by decide)).trans e.scripts.2)
  have table : readLE m1 (j.pl.vm + 128) 8 = j.pl.table :=
    (fields 128 8 (by decide) (by decide)).trans ((part (off := 128) 0 8 list (by decide)
      (by decide)).trans e.scripts.1)
  have version1 : readLE m1 (j.pl.vm + 80) 2 = 0 :=
    (fields 80 2 (by decide) (by decide)).trans ((fixed 80 2 (by decide)).trans version)
  have mark : readLE m1 (j.pl.vm + 82) 1 = readLE m (j.pl.vm + 82) 1 :=
    (fields 82 1 (by decide) (by decide)).trans (fixed 82 1 (by decide))
  have prog : readLE m1 (j.pl.vm + 392) 8 = readLE m (j.pl.vm + 392) 8 :=
    (fields 392 8 (by decide) (by decide)).trans (part (off := 384) 8 8 program (by decide)
      (by decide))
  have counted : readLE m1 (j.pl.vm + 376) 8 = 0 := by
    rw [mem1]
    exact ((fields_apart j.pl.vm (i := 376) (n := 8) (j := 160) (k := 8) (by decide)
      (by decide)).read_store _ _).trans (Scan.read_eight _ _ _)
  have below := e.index.2
  -- It selects the default case and counts the script.
  refine Stepping.arrives ⟨_, path, rfl⟩ fun t eq => ?_
  subst eq
  refine Stepping.arrives (Stepping.default_case h1.step.2.2 h1.step.1 self1 h1.engine.1
    h1.engine.2.2 index (by omega) (by rw [mark, prog]; exact kind))
    fun ⟨_, r2, m2⟩ ⟨pc2, sp2, g2, idx2, self2, mem2⟩ => ?_
  dsimp only at pc2 sp2 g2 idx2 self2 mem2
  subst pc2 mem2
  refine Stepping.arrives (Stepping.advances h1.step.2.2 h1.step.1 self2 idx2 h1.engine.2.1
    h1.engine.2.2) fun ⟨_, r3, m3⟩ ⟨pc3, sp3, g3, self3, mem3⟩ => ?_
  dsimp only at pc3 sp3 g3 self3 mem3
  subst pc3
  have own152 := index_own.1.after reset.grown
  obtain ⟨h3, writes, spent3⟩ := h1.indexed own152 (word (j.pl.index + 1))
  have keeps3 := h1.indexed_keeps keeps1 (word (j.pl.index + 1))
  rw [← mem3] at h3 writes spent3 keeps3
  have own168 : GoOwned j.p j.H w.a w.I (j.pl.vm + 168) 8 m2 :=
    (own' (j.pl.vm + 168, 8) (by simp [advanceWords])).after reset.grown
  have fields3 (off l : Nat) (fits : off + l ≤ 440) (away : off + l ≤ 152 ∨ 160 ≤ off) :
      readLE m3 (j.pl.vm + word off) l = readLE m2 (j.pl.vm + word off) l :=
    writes.read (.single (fields_apart j.pl.vm (i := off) (n := l) (j := 152) (k := 8)
      (by omega) (by omega)))
  have same3 : ∀ x, w.I x → m3 x = m x := fun x mem =>
    (writes x fun q one => by
      obtain rfl := List.mem_singleton.mp one
      exact own152.apart x mem).trans ((resets x (free x mem)).trans (same x mem))
  refine Stepping.arrives (tail (S := S) (n := j.pl.index + 1) (back := back) h3 self3
    (sp3.trans (sp2.trans sp1)) (g3.trans (g2.trans (g1.trans thread)))
    (by rw [mem3]; exact Scan.read_eight _ _ _)
    ((fields3 136 8 (by decide) (by decide)).trans count) (by omega)
    ((fields3 128 8 (by decide) (by decide)).trans table)
    ((fields3 80 2 (by decide) (by decide)).trans version1)
    (fun i ge lt => (entry i ge lt).kept fun x mem => ⟨mem, same3 x mem⟩)
    (own152.after spent3.grown) (own168.after spent3.grown) keeps3) fun t T => ⟨t, .refl, ?_⟩
  -- All changes together.
  have all : Changes [(w.a.sp - word 136, 88), (j.pl.vm + 376, 8), (j.pl.vm + 160, 8),
      (j.pl.vm + 152, 8), (j.pl.vm + 168, 8), (j.pl.vm + 176, 88)] heap t.mem := by
    refine (resets.mono fun q mem => ?_).trans ((writes.mono fun q mem => ?_).trans
      (T.changes.mono fun q mem => ?_))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact .tail _ (.head _)
      · exact .tail _ (.tail _ (.head _))
    · rw [List.mem_singleton.mp mem]
      exact .tail _ (.tail _ (.tail _ (.head _)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · exact .head _
      · exact .tail _ (.tail _ (.tail _ (.head _)))
      · exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
      · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have total : GoSpent j.H w.a.sp (advanceWords j.pl) 0 heap t.mem := by
    refine (GoSpent.changed h0.frame all (by have := h0.area.1; omega) (by decide)
      fun x mine q one => ?_).mono fun q one => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl | rfl | rfl | rfl
      · exact owned_free own376 mine
      · exact owned_free index_own.2 mine
      · exact owned_free index_own.1 mine
      · exact owned_free (own' (j.pl.vm + 168, 8) (by simp [advanceWords])) mine
      · exact Nat.le_trans (show 88 ≤ 112 by decide)
          (owned_free (own' (j.pl.vm + 176, 112) (by simp [advanceWords])) mine)
    · have zero (x : Word) : x = x + word 0 := (BitVec.add_zero x).symm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl | rfl | rfl | rfl
      · exact ⟨(j.pl.vm + 376, 8), by simp [advanceWords], 0, zero _, le_rfl⟩
      · exact ⟨(j.pl.vm + 152, 16), .head _, 8, by rw [BitVec.add_assoc]; rfl,
          show 8 + 8 ≤ 16 by decide⟩
      · exact ⟨(j.pl.vm + 152, 16), .head _, 0, zero _, show 0 + 8 ≤ 16 by decide⟩
      · exact ⟨(j.pl.vm + 168, 8), by simp [advanceWords], 0, zero _, le_rfl⟩
      · exact ⟨(j.pl.vm + 176, 112), .tail _ (.head _), 0, zero _, show 0 + 88 ≤ 112 by decide⟩
  have last (off : Nat) (fits : off + 8 ≤ 440) (high : 264 ≤ off) :
      readLE t.mem (j.pl.vm + word off) 8 = readLE m3 (j.pl.vm + word off) 8 :=
    T.changes.read fun q mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · have := h0.apart.flip.storeField 120 88 (by decide) |>.field off 8 fits
        rwa [show w.a.sp - word 256 + BitVec.ofNat 64 120 = w.a.sp - word 136 by
          rw [word, word]; bv_omega] at this
      · exact fields_apart j.pl.vm (i := off) (n := 8) (j := 152) (k := 8) (by omega) (by omega)
      · exact fields_apart j.pl.vm (i := off) (n := 8) (j := 168) (k := 8) (by omega) (by omega)
      · exact fields_apart j.pl.vm (i := off) (n := 8) (j := 176) (k := 88) (by omega) (by omega)
  have hold4 := (h0.words all (fun q mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact ⟨376, rfl, show 376 + 8 ≤ 440 by decide⟩
    · exact ⟨160, rfl, show 160 + 8 ≤ 440 by decide⟩
    · exact ⟨152, rfl, show 152 + 8 ≤ 440 by decide⟩
    · exact ⟨168, rfl, show 168 + 8 ≤ 440 by decide⟩
    · exact ⟨176, rfl, show 176 + 88 ≤ 440 by decide⟩) keeps hold).2
  exact ⟨T.pc, T.stack, T.thread, T.reply, hold4, (spent.wider sub le_rfl).trans total, T.index,
    ⟨(last 328 (by decide) (by decide)).trans ((fields3 328 8 (by decide) (by decide)).trans
      ((fields 328 8 (by decide) (by decide)).trans none)),
      (last 376 (by decide) (by decide)).trans ((fields3 376 8 (by decide) (by decide)).trans
        counted), T.separator⟩, T.token⟩

end BtcLean.Impl.ISA.RV64.Loop
