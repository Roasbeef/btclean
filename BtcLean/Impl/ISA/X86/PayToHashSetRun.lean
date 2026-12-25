import BtcLean.Impl.ISA.X86.PayToHashDropRun
import BtcLean.Impl.ISA.X86.PayToHashGetRun
import BtcLean.Impl.ISA.X86.PayToHashSet

/-!
  # The whole setStack routine on x86-64

  Checked claim: every run of the routine replaces the stack by the headers
  of the given array. The table of the stack must have room for them.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpCheckSig (Items)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {main vm src sp g link : Word}
  {depth d fee cost n cap size : Nat} {I : Word → Prop} {start first m : Memory} {s : State}
  {l : Segwit.Fields}

/-- The records that setStack writes. -/
abbrev setWrites (vm main : Word) (size : Nat) : List (Word × Nat) :=
  [(vm + 296, 8), (main, size)]

/-- What setStack needs besides its arguments. -/
structure Refill (p : Permissions) (H : GoHeap) (a : StackArea) (I : Word → Prop) (m : Memory)
    (vm main src : Word) (n cap size : Nat) : Prop where
  /-- The header of the stack. -/
  items : Items p H a I m vm main 0 cap
  /-- The table of the stack belongs to the engine. -/
  table : GoOwned p H a I main size m
  /-- The table has room for the headers. -/
  wide : 24 * n ≤ size ∧ n ≤ cap
  /-- The array. -/
  source : Source p H a m src (24 * n)
  /-- The table lies outside the engine. -/
  engine : DisjointRead main size vm 440
  /-- The array lies outside the engine and the table. -/
  far : DisjointRead vm 440 src (24 * n) ∧ DisjointRead main size src (24 * n)

/-- The premises hold during the whole routine. -/
theorem Refill.kept (h : Refill p H ⟨sp, depth, Set.layout.top⟩ I first vm main src n cap size)
    (b : Stage p H Set.layout (setWrites vm main size) sp g depth I start first l cost m) :
    Refill p H ⟨sp, depth, Set.layout.top⟩ I m vm main src n cap size ∧
      ∀ x, x < n → Copied m first src src x := by
  have grown := b.effect.grown
  have one : Clear (setWrites vm main size ++ Set.layout.area sp) (vm + 288) 8 := fun r mem => by
    rcases List.mem_append.mp mem with mem | mem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact .atOffsets vm (show ∀ i : Fin 8, 8 ≤ _ by decide)
      exact h.engine.field 288 8 (by decide)
    exact b.kept.clear h.items.table.1 r mem
  have two : Clear (setWrites vm main size ++ Set.layout.area sp) (vm + 304) 8 := fun r mem => by
    rcases List.mem_append.mp mem with mem | mem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact .atOffsets vm (show ∀ i : Fin 8, 8 ≤ _ by decide)
      exact h.engine.field 304 8 (by decide)
    exact b.kept.clear h.items.limit.1 r mem
  have three : Clear (setWrites vm main size ++ Set.layout.area sp) src (24 * n) := fun r mem => by
    rcases List.mem_append.mp mem with mem | mem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact h.far.1.storeField 296 8 (by decide)
      exact h.far.2
    exact b.kept.clear h.source r mem
  refine ⟨{ h with
    items := h.items.after b.effect one two
    table := h.table.after grown
    source := ⟨h.source.1, h.source.2.1.mono fun _ s => s.grown grown, h.source.2.2⟩ },
    fun x lt => ?_⟩
  have part (off : Nat) (le : off + 8 ≤ 24) :
      readLE m (src + word (24 * x) + BitVec.ofNat 64 off) 8 =
        readLE first (src + word (24 * x) + BitVec.ofNat 64 off) 8 := by
    rw [Set.shift]
    exact b.effect.read (h.source.2.1.field _ _ (by omega))
      fun r mem => (three r mem).field _ _ (by omega)
  have front := part 0 (by decide)
  rw [show src + word (24 * x) + BitVec.ofNat 64 0 = src + word (24 * x) from
    BitVec.add_zero _] at front
  exact ⟨by simpa using front, part 8 (by decide), part 16 (by decide)⟩

/-- Copies of a copy are copies. -/
theorem Copied.through {dst mid x : Word} {m1 m2 : Memory} {i : Nat} (h : Copied m2 m1 dst mid i)
    (k : Copied m1 first mid x i) : Copied m2 first dst x i :=
  ⟨h.1.trans (by simpa using k.1), h.2.1.trans k.2.1, h.2.2.trans k.2.2⟩

/-- The loop appends the headers from the first one upwards. -/
theorem set_loop (code : Linked p I start (Set.here, btcdAMD64SetStack)) (user : Canonical p)
    (tables : Opcodes p I start) (canonical : link.toNat < 2 ^ 47)
    (h : Refill p H ⟨sp, depth, Set.layout.top⟩ I first vm main src n cap size)
    (known : (104, 8, link) ∈ l) (j : Nat) :
    ∀ (i : Nat) (s : State), i + j = n →
      Stage p H Set.layout (setWrites vm main size) sp g depth I start first l cost s.mem →
      Runs (Set.here + 75) sp g s → s.regs 0 = word i → s.regs 1 = word n →
      s.regs 2 = vm + 288 → s.regs 6 = src → readLE s.mem (vm + 296) 8 = word i →
      (∀ x, x < i → Copied s.mem first main src x) →
      CheckedArrives p s fun u => Runs link (sp + word 112) g u ∧
        Stage p H Set.layout (setWrites vm main size) sp g depth I start first l cost u.mem ∧
        readLE u.mem (vm + 296) 8 = word n ∧ ∀ x, x < n → Copied u.mem first main src x := by
  have small := h.items.small
  have wide := h.wide
  have big := h.table.read.1
  induction j with
  | zero =>
    intro i s eq b run r0 r1 _ _ count copies
    obtain rfl : i = n := eq
    refine arrives_mono (Set.done b.kept known code user run r0 r1 canonical)
      fun u ⟨run, same⟩ => ?_
    rw [same]
    exact ⟨run, b, count, copies⟩
  | succ j next =>
    intro i s eq b run r0 r1 r2 r6 count copies
    have ⟨now, still⟩ := h.kept b
    subst eq
    refine arrives_bind (Set.load b.kept code user run r0 r1 r2 r6 (by omega) now.items (by omega)
      count ⟨now.source.1.field (24 * i) 24 (by omega), now.source.2.1.field (24 * i) 24 (by omega),
        now.source.2.2.field (24 * i) 24 (by omega)⟩)
      fun t ⟨run, ⟨t0, t1, t2, t6⟩, ⟨t3, t12, t10, t11, t8⟩, same⟩ => ?_
    rw [← same] at b now count
    refine arrives_bind (Set.append b code user tables run t0 t1 t2 t6 t3 t12 t10 t11 t8
      now.items.count now.table (by omega) (now.engine.field 296 8 (by decide)).flip
      ⟨.head _, .tail _ (.head _)⟩)
      fun u ⟨run, ⟨u0, u1, u2, u6⟩, b, count, header, writes⟩ => ?_
    refine next (i + 1) u (by omega) b run u0 u1 u2 u6 count fun x lt => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · refine (same ▸ copies x lt : Copied t.mem first main src x).spared writes fun r mem => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ((now.engine.field 296 8 (by decide)).flip.field (24 * x) 24 (by omega))
      exact slots_apart (by omega) (by omega)
    exact Copied.through header (still x (by omega))

/-- Every run on a stack with items replaces them by those of the array. -/
theorem set_run {old : Nat} (enter : GoEnter p H depth 40 Set.here btcdAMD64SetStack I start s)
    (code : Linked p I start (Set.here, btcdAMD64SetStack))
    (drop : Linked p I start (Drop.here, btcdAMD64DropN))
    (nip : Linked p I start (btcdAMD64NipNBase, btcdAMD64NipN)) (user : Canonical p)
    (tables : Opcodes p I start) (deep : 312 ≤ depth) (r0 : s.regs 0 = vm + 288)
    (r3 : s.regs 3 = src) (r1 : s.regs 1 = word n)
    (h : Refill p H ⟨s.regs 4, depth, 40⟩ I s.mem vm main src n cap size)
    (count : readLE s.mem (vm + 296) 8 = word (old + 1)) (some' : old + 1 < 2 ^ 31)
    (full : 24 * (old + 1) ≤ size) :
    CheckedArrives p s fun t => Back s t ∧ readLE t.mem (vm + 296) 8 = word n ∧
      (∀ x, x < n → Copied t.mem s.mem main src x) ∧
      GoEffect p writerAssert H (s.regs 4) (setWrites vm main size ++ [(s.regs 4 + 8, 32)]) 0
        s.mem t.mem := by
  have held := enter.frame.held
  have top : Set.layout.top ≤ 104 + 40 := by decide
  have fits : 104 + 208 ≤ depth := deep
  have low : vm + 288 + 8 = vm + 296 := BitVec.add_assoc _ _ _
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := Set.layout) (d := 208)
    (rs := setWrites vm main size) enter fits (by decide)
  have h : Refill p H ⟨sp, 208, Set.layout.top⟩ I s.mem vm main src n cap size := by
    subst down
    exact { h with
      items := h.items.within (k := 104) enter.frame fits top
      table := h.table.callee (k := 104) enter.frame fits top
      source := h.source.callee (k := 104) held fits top }
  refine arrives_bind (Set.enter b.kept code user (by decide) run r0 r3 r1
    (low ▸ .owned h.items.count)) fun t ⟨m, k, at_, t0, t3⟩ => ?_
  rw [low, count] at t3
  have b := b.turn k
  have ⟨now, _⟩ := h.kept b
  have inner : 8 + 200 ≤ 208 := le_rfl
  have tall : 24 ≤ 8 + Set.layout.top := by decide
  have ⟨items, same⟩ := items_enter now.items b.kept at_ inner tall
  have table := now.table
  have slots : Source p H ⟨sp, 208, Set.layout.top⟩ m main (24 * (old + 1)) := by
    have whole := Source.owned table
    exact ⟨span_front whole.1 full, span_front whole.2.1 full, span_front whole.2.2 full⟩
  refine arrives_bind (drop_run (at_.enter b.kept.frame drop inner tall (by decide)) drop nip user
    le_rfl t0 t3 some' items (same.trans ((k.word (.owned h.items.count)).trans count))
    (b.kept.passes at_ inner tall slots)) fun u ⟨back, _, count, effect⟩ => ?_
  have ⟨e, b⟩ := b.visit (qs := [(vm + 296, 8)]) at_ (by decide) effect
    (fun q mem => by rw [List.mem_singleton.mp mem]; exact .head _)
    (fun q mem => by obtain rfl := List.mem_singleton.mp mem; exact now.items.count)
    (of_decide_eq_true rfl) (by decide)
  refine arrives_bind (Set.begin b.kept code user (at_.back back))
    fun v ⟨run, ⟨v0, v1, v2, v6⟩, same⟩ => ?_
  rw [← same] at b count
  refine arrives_mono (set_loop code user tables enter.canonical h (by field_mem) n 0 v
    (Nat.zero_add n) b run v0 v1 v2 v6 count fun x lt => absurd lt (Nat.not_lt_zero x))
    fun w ⟨run, b, count, copies⟩ => ?_
  have ⟨back, effect⟩ := close b run
  exact ⟨back, count, copies, effect⟩

end BtcLean.Impl.ISA.X86.PayToHash
