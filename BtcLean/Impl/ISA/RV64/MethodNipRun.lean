import BtcLean.Impl.ISA.RV64.MethodNipMoves

/-!
  # btcd's nipN on RV64

  nipN removes the item at an index and returns it. All stack methods that
  remove an item call it.

  Checked claims:
  * For an index inside the stack the run returns the item, and the stack holds
    the other items in their old order.
  * For any other index the run returns a new script error for an invalid stack
    operation, and the stack is unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Nip

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The registers of nipN after a successful run: the item and no error. -/
structure Popped (x : Item) (r : Nat → Word) : Prop where
  /-- The address of the item. -/
  ptr : r 10 = x.ptr
  /-- The length of the item. -/
  size : r 11 = word x.bytes.length
  /-- The capacity of the item. -/
  room : r 12 = word x.cap
  /-- The error is nil. -/
  fine : r 13 = 0 ∧ r 14 = 0

variable {p : Permissions} {lib : Library} {H : GoHeap} {rs : List (Word × Nat)}
  {sp g stk main link : Word} {depth slots cost : Nat} {I : Word → Prop}
  {start first : Memory} {xs hi lo : List Item} {x : Item} {i : Int} {s : State}

/-- The routine removes the item with `hi` above it and `lo` below it. -/
theorem remove
    (b : StackStage p H layout rs sp g depth I start first stk main slots [(0, 8, link)] cost
      (hi ++ x :: lo) s.mem)
    (needs : StackNeeds p lib H I start) (deep : 56 ≤ depth) (even : link &&& ~~~1 = link)
    (run : Runs (here + 120) sp g s) (at_ : s.regs 10 = stk)
    (index : ((s.regs 11).truncate 32).toInt = hi.length)
    (size : s.regs 12 = word (hi ++ x :: lo).length) :
    Served p lib (fun t => Runs link (sp + word 136) g t ∧ Popped x t.regs ∧
      StackStage p H layout rs sp g depth I start first stk main slots [] cost (hi ++ lo)
        t.mem) s := by
  have code := needs.nip
  have room := b.holds.room
  simp only [List.length_append, List.length_cons] at room
  have few := b.owned.small
  refine .block (pick b code run at_ index size) fun u ⟨same, run, r⟩ => ?_
  rw [← same] at b
  rcases List.eq_nil_or_concat hi with rfl | ⟨_, _, eq⟩
  · exact Served.block (top b code even run r) fun t ⟨run, ⟨r10, r11, r12, r13, r14⟩, b⟩ =>
      .done ⟨run, ⟨r10, r11, r12, r13, r14⟩, b.forget nofun⟩
  have some' : 0 < hi.length := by rw [eq]; simp
  have finish {l : Segwit.Fields} {t : State}
      (b : StackStage p H layout rs sp g depth I start first stk main slots l cost (hi ++ lo)
        t.mem)
      (sub : ∀ q ∈ [(56, 8, word x.cap), (48, 8, word x.bytes.length), (88, 8, x.ptr),
        (0, 8, link)], q ∈ l) (run : Runs (here + 408) sp g t) :
      Served p lib (fun t => Runs link (sp + word 136) g t ∧ Popped x t.regs ∧
        StackStage p H layout rs sp g depth I start first stk main slots [] cost (hi ++ lo)
          t.mem) t :=
    Served.block (leave (b.forget sub).stage code even run)
      fun v ⟨run, same, r10, r11, r12, r13, r14⟩ =>
        .done ⟨run, ⟨r10, r11, r12, r13, r14⟩, by rw [same]; exact b.forget nofun⟩
  refine .block (split b code run r some') fun u ⟨b, r, many, way⟩ => ?_
  rcases way with ⟨rfl, run⟩ | ⟨some'', run⟩
  · refine .block (lowest b code run r (by simpa using many))
      fun u ⟨m, b, at_, r10, r11, r13, r12, r14⟩ => ?_
    refine (b.body.slide at_ needs.slices deep (by decide) r10 (by
        rw [r11, List.length_nil, ScriptStack.slot_zero]) (by rw [r13]; rfl) r12 r14 (by omega)
        some' (by omega)).bind fun t ⟨run, b⟩ => ?_
    rw [List.append_nil] at b
    exact Served.block (lowered b code run) fun v ⟨b, run⟩ =>
      finish (by rwa [List.append_nil]) (by simp [saved]) run
  refine .block (middle b code run r many some')
    fun u ⟨m, b, at_, r10, r11, r13, r12, r14⟩ => ?_
  refine (b.slide at_ needs.slices deep (by decide) r10 r11 r13 r12 r14 (by omega) some'
    (by omega)).bind fun t ⟨run, b⟩ => ?_
  exact Served.block (joined b code needs.slices.quiet run) fun v ⟨b, run⟩ =>
    finish b (by simp [saved]) run

/-- The routine returns an error for an index outside the stack. -/
theorem refused
    (b : Stage p H layout rs sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64NipN)) (needs : ErrorNeeds p lib H I start)
    (even : link &&& ~~~1 = link)
    (run : Runs (here + 62) sp g s) (room : cost + H.charge 24 ≤ H.room first) :
    Served p lib (fun t => Runs link (sp + word 136) g t ∧
      StackFault p H (t.regs 13) (t.regs 14) first t.mem ∧
        Stage p H layout rs sp g depth I start first [] (cost + H.charge 24) t.mem) s := by
  refine .block (complain b code run) fun u ⟨m, ptr, k, at_, r10, r11⟩ => ?_
  have e112 := rv_known% k 112 8 (word 28)
  have e120 := rv_known% k 120 8 ptr
  have e128 := rv_known% k 128 8 (word 31)
  have slot (off j : Nat) : sp + word off + word j = sp + word (off + j) := by
    rw [word, word, word, BitVec.ofNat_add, BitVec.add_assoc]
  refine (b.turn k).box needs at_ (by decide) r10 r11 (by decide)
    ⟨e112, (congrArg (readLE m · 8) (slot 112 8)).trans e120,
      (congrArg (readLE m · 8) (slot 112 16)).trans e128⟩ room
    (by simp [Segwit.Avoid, Layout.top]) (by decide) fun t run b2 new => ?_
  refine .block (refuse (b2.forget (by simp)) code even run)
    fun v ⟨run, same, r13, r14⟩ => .done ⟨run, ⟨r13, _, _, by rw [r14, same]; exact new⟩, ?_⟩
  rw [same]
  exact b2.forget nofun

/-- What the caller of nipN finds after the run. -/
def Outcome (p : Permissions) (H : GoHeap) (sp stk main : Word) (slots : Nat) (m : Memory)
    (t : State) : Option (Item × List Item) → Prop
  | some (x, ys) => Popped x t.regs ∧ Holds t.mem stk main slots ys ∧
      GoSpent H sp (ranges stk main slots ++ [(sp + 8, 16)]) 0 m t.mem
  | none => StackFault p H (t.regs 13) (t.regs 14) m t.mem ∧
      GoSpent H sp [(sp + 8, 16)] (H.charge 24) m t.mem

/-- nipN removes the item at the index, or it returns an error and removes
nothing. -/
theorem nip_run (enter : GoEnter p H depth 24 here btcdRV64NipN I start s)
    (needs : StackNeeds p lib H I start) (deep : 192 ≤ depth)
    (at_ : s.regs 10 = stk) (index : ((s.regs 11).truncate 32).toInt = i)
    (owned : Owned p H ⟨s.regs 2, depth, 24⟩ I stk main slots s.mem)
    (holds : Holds s.mem stk main slots xs) (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      Outcome p H (s.regs 2) stk main slots s.mem t (StackMoves.nip i xs)) s := by
  obtain ⟨sp, rfl, run, b, close⟩ := StackStage.place (L := layout) (d := depth - 136) enter
    (show 136 + (depth - 136) ≤ depth by omega) (by decide) owned holds
  obtain ⟨_, rfl, -, still, leave⟩ := Stage.place (L := layout) (d := depth - 136) (rs := [])
    enter (show 136 + (depth - 136) ≤ depth by omega) (by decide)
  refine .block (check b needs.nip run rfl at_ index) fun u ⟨k, r10, r11, way⟩ => ?_
  have b1 := b.turn k
  rcases way with ⟨out, run⟩ | ⟨⟨low, high⟩, run, r12⟩
  · rw [StackMoves.nip_none out]
    refine (refused (still.turn k) needs.nip needs.errors enter.even run (by omega)).mono
      fun t ⟨run, fault, b2⟩ => ?_
    have ⟨back, e⟩ := leave b2 run
    exact ⟨back, fault, by simpa using e⟩
  obtain ⟨hi, x, lo, rfl, size, eq⟩ := StackMoves.nip_split low high
  rw [eq]
  refine (remove b1 needs (by omega) enter.even run r10 (by rw [r11, index]; omega) r12).mono
    fun t ⟨run, popped, b2⟩ => ?_
  have ⟨back, e⟩ := close b2.stage run
  exact ⟨back, popped, b2.holds, e⟩

/-- For an index outside the stack nipN needs only the code that builds an
error. -/
theorem nip_refuses (enter : GoEnter p H depth 24 here btcdRV64NipN I start s)
    (code : Linked p I start (here, btcdRV64NipN)) (needs : ErrorNeeds p lib H I start)
    (deep : 136 ≤ depth) (at_ : s.regs 10 = stk) (index : ((s.regs 11).truncate 32).toInt = i)
    (owned : Owned p H ⟨s.regs 2, depth, 24⟩ I stk main slots s.mem)
    (holds : Holds s.mem stk main slots xs) (room : H.charge 24 ≤ H.room s.mem)
    (out : StackMoves.nip i xs = none) :
    Served p lib (fun t => Back s t ∧ StackFault p H (t.regs 13) (t.regs 14) s.mem t.mem ∧
      GoSpent H (s.regs 2) [(s.regs 2 + 8, 16)] (H.charge 24) s.mem t.mem) s := by
  obtain ⟨sp, rfl, run, b, -⟩ := StackStage.place (L := layout) (d := depth - 136) enter
    (show 136 + (depth - 136) ≤ depth by omega) (by decide) owned holds
  obtain ⟨_, rfl, -, still, leave⟩ := Stage.place (L := layout) (d := depth - 136) (rs := [])
    enter (show 136 + (depth - 136) ≤ depth by omega) (by decide)
  refine .block (check b code run rfl at_ index) fun u ⟨k, r10, r11, way⟩ => ?_
  rcases way with ⟨-, run⟩ | ⟨⟨low, high⟩, -⟩
  · refine (refused (still.turn k) code needs enter.even run (by omega)).mono
      fun t ⟨run, fault, b2⟩ => ?_
    have ⟨back, e⟩ := leave b2 run
    exact ⟨back, fault, by simpa using e⟩
  obtain ⟨hi, x, lo, -, -, eq⟩ := StackMoves.nip_split low high
  rw [eq] at out
  cases out

end BtcLean.Impl.ISA.RV64.Method.Nip
