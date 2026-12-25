import BtcLean.Impl.ISA.RV64.LoopInstall

/-!
  # The end of btcd's Step between two scripts on RV64

  All cases of Step meet at one place, after the index of the script is set.
  From there Step skips one empty script. Then it installs the next script, or
  it reports that the engine is done.

  Checked claims:
  * Step returns nil. The engine is done if and only if no script is left. If
    there is one, then the tokenizer is before its first opcode.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

/-- The scripts of the engine: the bytes, the address and the capacity of each
one. -/
abbrev Scripts := Nat → List UInt8 × Word × Nat

/-- The script that comes next if the index is `n`. One empty script is
skipped. -/
def nextIndex (S : Scripts) (n k : Nat) : Nat := if n < k ∧ (S n).1 = [] then n + 1 else n

/-- Step returned nil at the end of a script. The engine goes on with the script
`i`, or it is done. -/
structure Turned (a : StackArea) (g vm back : Word) (S : Scripts) (i k : Nat) (m : Memory)
    (t : State) : Prop where
  /-- The return address. -/
  pc : t.pc = back &&& ~~~1
  /-- The stack pointer. -/
  stack : t.regs 2 = a.sp
  /-- The goroutine. -/
  thread : t.regs 27 = g
  /-- Whether the engine is done, and no error. -/
  reply : t.regs 10 = (if i < k then 0 else 1) ∧ t.regs 11 = 0
  /-- The changes. -/
  changes : Changes [(a.sp - word 136, 88), (vm + 152, 8), (vm + 168, 8), (vm + 176, 88)] m t.mem
  /-- The index of the script. -/
  index : readLE t.mem (vm + 152) 8 = word i
  /-- No OP_CODESEPARATOR was executed. -/
  separator : readLE t.mem (vm + 168) 8 = 0
  /-- The tokenizer is before the first opcode. -/
  token : i < k → TokenAt vm (S i).2.1 (S i).1.length (S i).2.2 0 t.mem ∧
    readLE t.mem (vm + 208) 4 = 0xffffffff

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g vm back table : Word}
  {I : Word → Prop} {m : Memory} {r : Nat → Word} {n i k : Nat} {S : Scripts}

/-- Two fields of the engine. -/
theorem fields_apart (vm : Word) {i j n k : Nat} (order : i + n ≤ j ∨ j + k ≤ i)
    (small : i + n ≤ 440 ∧ j + k ≤ 440) : DisjointRead (vm + word j) k (vm + word i) n :=
  ScriptStack.parts_apart vm order (by omega)

/-- From the choice of the script to the return. -/
theorem settles (h : Frames p H a g I vm m) (self : r 5 = vm) (width : r 8 = 24)
    (stack : r 2 = a.sp - word 256) (thread : r 27 = g)
    (index : readLE m (vm + 152) 8 = word i) (count : readLE m (vm + 136) 8 = word k)
    (small : k < 2 ^ 63 ∧ i < 2 ^ 63) (list : readLE m (vm + 128) 8 = table)
    (version : readLE m (vm + 80) 2 = 0)
    (entry : i < k → ScriptAt p I m table i (S i).2.1 (S i).2.2 (S i).1)
    (own : GoOwned p H a I (vm + 168) 8 m) (keeps : Keeps back vm a.sp m) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 862, r, m⟩ (Turned a g vm back S i k m) := by
  have widen {t : State} (h : Changes [(a.sp - word 136, 88), (vm + 168, 8), (vm + 176, 88)] m
      t.mem) : Changes [(a.sp - word 136, 88), (vm + 152, 8), (vm + 168, 8), (vm + 176, 88)] m
      t.mem := h.mono fun q mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact .head _
    · exact .tail _ (.tail _ (.head _))
    · exact .tail _ (.tail _ (.tail _ (.head _)))
  have keep {t : State} (c : Changes [(a.sp - word 136, 88), (vm + 168, 8), (vm + 176, 88)] m
      t.mem) : readLE t.mem (vm + 152) 8 = word i := by
    refine (c.read fun q mem => ?_).trans index
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · have := h.apart.flip.storeField 120 88 (by decide) |>.field 152 8 (by decide)
      rwa [show a.sp - word 256 + BitVec.ofNat 64 120 = a.sp - word 136 by
        rw [word, word]; bv_omega] at this
    · exact fields_apart vm (i := 152) (n := 8) (j := 168) (k := 8) (by decide) (by decide)
    · exact fields_apart vm (i := 152) (n := 8) (j := 176) (k := 88) (by decide) (by decide)
  by_cases more : i < k
  · refine Stepping.arrives (installs h self width stack thread index count small.1 more list
      version (entry more) own keeps)
      fun t ⟨pc, sp, g', ten, eleven, changes, sep, token, position⟩ => ⟨t, .refl, ?_⟩
    exact ⟨pc, sp, g', ⟨by rw [ten, ite_eq_left more], eleven⟩, widen changes, keep changes, sep,
      fun _ => ⟨token, position⟩⟩
  obtain ⟨read, write, align⟩ := h.spans
  obtain ⟨⟨_, r1, m1⟩, path, pc1, sp1, g1, mem1⟩ := Stepping.finishes h.step.2.2 h.step.1 self
    h.engine.1 h.engine.2.1 h.engine.2.2 index count small.2 (Nat.not_lt.mp more)
  dsimp only at pc1 sp1 g1 mem1
  subst pc1
  have writes : Changes [(a.sp - word 136, 88), (vm + 168, 8), (vm + 176, 88)] m m1 := by
    rw [mem1]
    exact .store (off := 0) (.tail _ (.head _)) (by decide) (BitVec.add_zero _).symm _ _
  have link : readLE m1 (a.sp - word 256) 8 = back := by
    rw [mem1]
    have := (h.apart.storeField 168 8 (by decide)).field 0 8 (by decide)
    rw [show a.sp - word 256 + BitVec.ofNat 64 0 = a.sp - word 256 from BitVec.add_zero _] at this
    exact (this.read_store _ _).trans keeps.1
  obtain ⟨t, more', pc2, sp2, g2, ten, eleven, mem2⟩ := Stepping.ends (path.mapped h.step.2.2
    h.step.1.2) h.step.1 (sp1.trans stack) (slot_first 8 read align (by decide) (by decide)) link
  refine ⟨t, path.trans more', pc2, ?_, g2.trans (g1.trans thread),
    ⟨by rw [ten, ite_eq_right more], eleven⟩, widen (by rwa [mem2]), keep (by rwa [mem2]), ?_,
    fun yes => absurd yes more⟩
  · rw [sp2]
    exact BitVec.sub_add_cancel _ _
  · rw [mem2, mem1]
    exact Scan.read_eight _ _ _

/-- A store to the index of the script. -/
theorem Frames.indexed (h : Frames p H a g I vm m) (own : GoOwned p H a I (vm + 152) 8 m)
    (v : Word) : Frames p H a g I vm (storeLE 8 m (vm + 152) v) ∧
      Changes [(vm + 152, 8)] m (storeLE 8 m (vm + 152) v) ∧
      GoSpent H a.sp [(vm + 152, 8)] 0 m (storeLE 8 m (vm + 152) v) := by
  have writes : Changes [(vm + 152, 8)] m (storeLE 8 m (vm + 152) v) :=
    .store (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm _ _
  have spent : GoSpent H a.sp [(vm + 152, 8)] 0 m (storeLE 8 m (vm + 152) v) :=
    .store own (.head _) writes
  exact ⟨h.after spent fun x mem q one => by
    obtain rfl := List.mem_singleton.mp one
    exact own.apart x mem, writes, spent⟩

/-- A store to the index keeps the words of Step. -/
theorem Frames.indexed_keeps (h : Frames p H a g I vm m) (keeps : Keeps back vm a.sp m) (v : Word) :
    Keeps back vm a.sp (storeLE 8 m (vm + 152) v) := by
  have keep (off : Nat) (fits : off + 8 ≤ 296) :
      readLE (storeLE 8 m (vm + 152) v) (a.sp - word 256 + word off) 8 =
        readLE m (a.sp - word 256 + word off) 8 :=
    ((h.apart.storeField 152 8 (by decide)).field off 8 fits).read_store _ _
  have k0 := keep 0 (by decide)
  rw [show a.sp - word 256 + word 0 = a.sp - word 256 from BitVec.add_zero _] at k0
  exact ⟨k0.trans keeps.1, (keep 248 (by decide)).trans keeps.2.1,
    (keep 264 (by decide)).trans keeps.2.2⟩

/-- From the place where all cases of Step meet to its return. The index is `n`
there. -/
theorem tail (h : Frames p H a g I vm m) (self : r 5 = vm)
    (stack : r 2 = a.sp - word 256) (thread : r 27 = g)
    (index : readLE m (vm + 152) 8 = word n) (count : readLE m (vm + 136) 8 = word k)
    (small : k < 2 ^ 62 ∧ n < 2 ^ 62) (list : readLE m (vm + 128) 8 = table)
    (version : readLE m (vm + 80) 2 = 0)
    (entry : ∀ i, n ≤ i → i < k → ScriptAt p I m table i (S i).2.1 (S i).2.2 (S i).1)
    (own : GoOwned p H a I (vm + 152) 8 m) (own' : GoOwned p H a I (vm + 168) 8 m)
    (keeps : Keeps back vm a.sp m) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + word 814, r, m⟩
      (Turned a g vm back S (nextIndex S n k) k m) := by
  by_cases more : n < k
  swap
  · have eq : nextIndex S n k = n := ite_eq_right fun yes => more yes.1
    rw [eq]
    refine Stepping.arrives (Stepping.skips_none h.step.2.2 h.step.1 self h.engine.1 h.engine.2.2
      index count (by omega) (Nat.not_lt.mp more))
      fun ⟨_, r1, m1⟩ ⟨pc1, sp1, g1, self1, width1, mem1⟩ => ?_
    dsimp only at pc1 sp1 g1 self1 width1 mem1
    subst pc1 mem1
    exact settles h self1 width1 (sp1.trans stack) (g1.trans thread) index count (by omega) list
      version (entry n le_rfl) own' keeps
  have e := entry n le_rfl more
  obtain ⟨⟨_, r1, m1⟩, path, pc1, sp1, g1, self1, width1, mem1⟩ := Stepping.skips
    (len := (S n).1.length) h.step.2.2 h.step.1 self h.engine.1 h.engine.2.1 h.engine.2.2
    index count (by omega) more list (e.record.1.mono fun _ s => s.1) e.lined
    e.record.2.2.1 (by have := e.size; omega)
  dsimp only at pc1 sp1 g1 self1 width1 mem1
  subst pc1
  by_cases none : (S n).1 = []
  swap
  · have eq : nextIndex S n k = n := ite_eq_right fun yes => none yes.2
    rw [eq]
    rw [ite_eq_right (by simpa using none)] at mem1
    subst mem1
    refine Stepping.arrives ⟨_, path, rfl⟩ fun t eq => ?_
    subst eq
    exact settles h self1 width1 (sp1.trans stack) (g1.trans thread) index count (by omega) list
      version (entry n le_rfl) own' keeps
  have eq : nextIndex S n k = n + 1 := ite_eq_left ⟨more, none⟩
  rw [eq]
  rw [ite_eq_left (by simp [none])] at mem1
  obtain ⟨h1, writes, spent⟩ := h.indexed own (word (n + 1))
  have keeps1 := h.indexed_keeps keeps (word (n + 1))
  rw [← mem1] at h1 writes spent keeps1
  have fields (off l : Nat) (fits : off + l ≤ 440) (away : off + l ≤ 152 ∨ 160 ≤ off) :
      readLE m1 (vm + word off) l = readLE m (vm + word off) l :=
    writes.read (.single (fields_apart vm (i := off) (n := l) (j := 152) (k := 8) (by omega)
      (by omega)))
  refine Stepping.arrives ⟨_, path, rfl⟩ fun t eq => ?_
  subst eq
  refine Stepping.arrives (settles (S := S) (i := n + 1) h1 self1 width1 (sp1.trans stack)
    (g1.trans thread) (by rw [mem1]; exact Scan.read_eight _ _ _)
    ((fields 136 8 (by decide) (by decide)).trans count) (by omega)
    ((fields 128 8 (by decide) (by decide)).trans list)
    ((fields 80 2 (by decide) (by decide)).trans version)
    (fun lt => (entry (n + 1) (Nat.le_succ _) lt).kept fun x mem => ⟨mem, ?_⟩)
    (own'.after spent.grown) keeps1) fun t T => ⟨t, .refl, { T with
      changes := (writes.mono fun q mem => ?_).trans T.changes }⟩
  · exact writes x fun q one => by
      obtain rfl := List.mem_singleton.mp one
      exact own.apart x mem
  · rw [List.mem_singleton.mp mem]
    exact .tail _ (.head _)

end BtcLean.Impl.ISA.RV64.Loop
