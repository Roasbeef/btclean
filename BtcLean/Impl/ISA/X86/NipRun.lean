import BtcLean.Impl.ISA.X86.NipMoves
import BtcLean.Impl.ISA.X86.StackNeeds

/-!
  # btcd's nipN on x86-64

  nipN removes one item of the stack and returns it. This is the only routine
  that removes stack items, so every failure of a stack opcode for lack of items
  starts here.

  Checked claims:
  * For an index inside the stack the run returns the item and no error, and the
    stack holds the other items in the same order.
  * For every other index, also a negative one, the run returns a new script
    error for an invalid stack operation, and the stack stays as it was.
  * Outside its stack area a successful run changes only the length and the
    array of the stack. A failed run changes nothing there, but it allocates the
    error.
-/

namespace BtcLean.Impl.ISA.X86.Nip

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.Spend (ErrorAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Pop (here layout)

set_option maxRecDepth 32768

/-- The registers of nipN after a successful run: the item and no error. -/
structure Popped (x : Item) (r : Nat → Word) : Prop where
  /-- The address of the item. -/
  ptr : r 0 = x.ptr
  /-- The length of the item. -/
  size : r 3 = word x.bytes.length
  /-- The capacity of the item. -/
  room : r 1 = word x.cap
  /-- The error is nil. -/
  fine : r 7 = 0 ∧ r 6 = 0

variable {p : Permissions} {lib : Library} {H : GoHeap} {rs : List (Word × Nat)}
  {sp g stk main link : Word} {depth slots cost d : Nat} {I : Word → Prop}
  {start first : Memory} {xs hi lo : List Item} {x : Item} {i : Int} {s : State}

/-- The routine removes the item with `hi` above it and `lo` below it. -/
theorem remove
    (b : StackStage p H layout rs sp g depth I start first stk main slots [(136, 8, link)] cost
      (hi ++ x :: lo) s.mem)
    (needs : StackNeeds p lib H d I start) (deep : 72 ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + 110) sp g s) (at_ : s.regs 0 = stk)
    (index : ((s.regs 3).truncate 32).toInt = hi.length)
    (size : s.regs 6 = word (hi ++ x :: lo).length) :
    Served p lib (fun t => Runs link (sp + word 144) g t ∧ Popped x t.regs ∧
      StackStage p H layout rs sp g depth I start first stk main slots [] cost (hi ++ lo)
        t.mem) s := by
  have user := needs.slices.user
  have code := needs.nip
  have room := b.holds.room
  simp only [List.length_append, List.length_cons] at room
  have few := b.owned.small
  refine .block (pick b code user run at_ index size) fun u ⟨same, run, r⟩ => ?_
  rw [← same] at b
  rcases List.eq_nil_or_concat hi with rfl | ⟨_, _, eq⟩
  · exact Served.block (top b code user canonical run r) fun t ⟨run, r0, r3, r1, r7, r6, b⟩ =>
      .done ⟨run, ⟨r0, r3, r1, r7, r6⟩, b.forget nofun⟩
  have some' : 0 < hi.length := by rw [eq]; simp
  have finish {l : Segwit.Fields} {t : State}
      (b : StackStage p H layout rs sp g depth I start first stk main slots l cost (hi ++ lo)
        t.mem)
      (sub : ∀ q ∈ [(48, 8, word x.cap), (40, 8, word x.bytes.length), (80, 8, x.ptr),
        (136, 8, link)], q ∈ l) (run : Runs (here + 529) sp g t) :
      Served p lib (fun t => Runs link (sp + word 144) g t ∧ Popped x t.regs ∧
        StackStage p H layout rs sp g depth I start first stk main slots [] cost (hi ++ lo)
          t.mem) t :=
    Served.block (leave (b.forget sub).stage code user canonical run)
      fun v ⟨run, same, r0, r3, r1, r7, r6⟩ =>
        .done ⟨run, ⟨r0, r3, r1, r7, r6⟩, by rw [same]; exact b.forget nofun⟩
  refine .block (split b code user run r some') fun u ⟨b, r, many, way⟩ => ?_
  rcases way with ⟨rfl, run⟩ | ⟨some'', run⟩
  · refine .block (lowest b code user (by omega) run r (by simpa using many))
      fun u ⟨m, b, at_, r0, r3, r7, r1, r6⟩ => ?_
    refine (b.body.slide at_ needs.slices deep (by decide) r0 (by
        rw [r3, List.length_nil, ScriptStack.slot_zero]) (by rw [r7]; rfl) r1 r6 (by omega) some'
        (by omega)).bind fun t ⟨run, b⟩ => ?_
    rw [List.append_nil] at b
    exact Served.block (lowered b code user run) fun v ⟨b, run⟩ =>
      finish (by rwa [List.append_nil]) (by simp [saved]) run
  refine .block (middle b code user (by omega) run r many some')
    fun u ⟨m, b, at_, r0, r3, r7, r1, r6⟩ => ?_
  refine (b.slide at_ needs.slices deep (by decide) r0 r3 r7 r1 r6 (by omega) some'
    (by omega)).bind fun t ⟨run, b⟩ => ?_
  exact Served.block (joined b code user needs.slices.quiet run) fun v ⟨b, run⟩ =>
    finish b (by simp [saved]) run

/-- The routine returns an error for an index outside the stack. -/
theorem refused
    (b : Stage p H layout rs sp g depth I start first [(136, 8, link)] cost s.mem)
    (needs : StackNeeds p lib H d I start) (deep : 8 + d ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + 40) sp g s) (room : cost + H.charge 24 ≤ H.room first) :
    Served p lib (fun t => Runs link (sp + word 144) g t ∧
      StackFault p H (t.regs 7) (t.regs 6) first t.mem ∧
        Stage p H layout rs sp g depth I start first [] (cost + H.charge 24) t.mem) s := by
  have user := needs.slices.user
  have code := needs.nip
  refine .block (complain b code user (by omega) run) fun u ⟨m, ptr, k, at_, r0, r3⟩ => ?_
  have e104 := known% k 104 8 (word 28)
  have e112 := known% k 112 8 ptr
  have e120 := known% k 120 8 (word 31)
  have b1 := b.turn k
  have slot (off j : Nat) : sp + word off + word j = sp + word (off + j) := by
    rw [word, word, word, BitVec.ofNat_add, BitVec.add_assoc]
  refine b1.kept.box needs.boxes at_ needs.box (off := 104) deep (by decide) needs.type r0 r3
    (by decide) (by decide) ⟨e104, (congrArg (readLE m · 8) (slot 104 8)).trans e112,
      (congrArg (readLE m · 8) (slot 104 16)).trans e120⟩ ?_ ?_ (by decide) fun t run k1 new => ?_
  · have := b1.effect.grown.room
    omega
  · simp [Segwit.Avoid, Layout.top]
  have b2 := b1.turn k1
  have old := new.before b1.effect.grown
  refine .block (refuse (b2.forget (by simp)) code user canonical run)
    fun v ⟨run, same, r7, r6⟩ => .done ⟨run, ⟨r7, _, _, by rw [r6, same]; exact old⟩, ?_⟩
  rw [same]
  simpa using b2.forget (l' := []) nofun

/-- What the caller of nipN finds after the run. -/
def Outcome (p : Permissions) (H : GoHeap) (sp stk main : Word) (slots : Nat) (m : Memory)
    (t : State) : Option (Item × List Item) → Prop
  | some (x, ys) => Popped x t.regs ∧ Holds t.mem stk main slots ys ∧
      GoEffect p writerAssert H sp (ranges stk main slots ++ [(sp + 8, 16)]) 0 m t.mem
  | none => StackFault p H (t.regs 7) (t.regs 6) m t.mem ∧
      GoEffect p writerAssert H sp [(sp + 8, 16)] (H.charge 24) m t.mem

/-- nipN removes the item at the index, or it returns an error and removes
nothing. -/
theorem nip_run (enter : GoEnter p H depth 24 here btcdAMD64NipN I start s)
    (needs : StackNeeds p lib H d I start) (deep : 144 + d ≤ depth ∧ 208 ≤ depth)
    (at_ : s.regs 0 = stk) (index : ((s.regs 3).truncate 32).toInt = i)
    (owned : Owned p H ⟨s.regs 4, depth, 24⟩ I stk main slots s.mem)
    (holds : Holds s.mem stk main slots xs) (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      Outcome p H (s.regs 4) stk main slots s.mem t (StackMoves.nip i xs)) s := by
  obtain ⟨sp, rfl, run, b, close⟩ := StackStage.place (L := layout) (d := depth - 136) enter
    (show 136 + (depth - 136) ≤ depth by omega) (by decide) owned holds
  obtain ⟨_, rfl, -, still, leave⟩ := Stage.place (L := layout) (d := depth - 136) (rs := [])
    enter (show 136 + (depth - 136) ≤ depth by omega) (by decide)
  refine .block (check b needs.nip needs.slices.user run at_ index) fun u ⟨k, r0, r3, way⟩ => ?_
  have b1 := b.turn k
  rcases way with ⟨out, run⟩ | ⟨⟨low, high⟩, run, r6⟩
  · rw [StackMoves.nip_none out]
    refine (refused (still.turn k) needs (by omega) enter.canonical run (by omega)).mono
      fun t ⟨run, fault, b2⟩ => ?_
    have ⟨back, e⟩ := leave b2 run
    exact ⟨back, fault, by simpa using e⟩
  obtain ⟨hi, x, lo, rfl, size, eq⟩ := StackMoves.nip_split low high
  rw [eq]
  refine (remove b1 needs (by omega) enter.canonical run r0 (by rw [r3, index]; omega) r6).mono
    fun t ⟨run, popped, b2⟩ => ?_
  have ⟨back, e⟩ := close b2.stage run
  exact ⟨back, popped, b2.holds, e⟩

end BtcLean.Impl.ISA.X86.Nip
