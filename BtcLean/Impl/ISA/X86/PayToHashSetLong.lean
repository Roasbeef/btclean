import BtcLean.Impl.ISA.GoSpentFrame
import BtcLean.Impl.ISA.X86.PayToHashFar
import BtcLean.Impl.ISA.X86.PayToHashSetRun
import BtcLean.Impl.ISA.X86.PayToHashSetTable

/-!
  # setStack for any number of items on x86-64

  The table of the main stack has room for 1,003 items. For more items setStack
  asks growslice for longer tables on the way.

  Checked claims:
  * Every pass of the loop appends one header, also if the table is full.
  * Every run of the routine replaces the stack by the headers of the given
    array. The heap that it takes grows linearly with their number.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The loop has appended `i` of the `n` headers of the array at `src`. -/
structure Pass (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (rs : List (Word × Nat)) (vm src link : Word) (n rate fee : Nat)
    (main : Word) (cap i : Nat) (s : State) : Prop where
  /-- The frame. Each new row has its price, and the first part costs `fee`. -/
  stage : Stage p H Set.layout rs sp g depth I start first (Set.saved (vm + 288) src link n)
    (fee + (cap - 1003) * rate) s.mem
  /-- The table. -/
  tabled : Tabled p H ⟨sp, depth, Set.layout.top⟩ I first rs vm main cap s.mem
  /-- It is not much longer than necessary. -/
  bound : cap = 1003 ∨ cap ≤ 2 * n
  /-- The head of the loop. -/
  run : Runs (Set.here + 75) sp g s
  /-- The registers. -/
  regs : s.regs 0 = word i ∧ s.regs 1 = word n ∧ s.regs 2 = vm + 288 ∧ s.regs 6 = src
  /-- The length of the stack. -/
  count : i ≤ cap ∧ readLE s.mem (vm + 296) 8 = word i
  /-- The headers so far. -/
  copies : ∀ x, x < i → Copied s.mem first main src x

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link vm main src : Word}
  {depth d n cap i rate fee : Nat} {I : Word → Prop} {start first m : Memory} {s : State}
  {rs : List (Word × Nat)}

/-- The headers of the array keep their values. -/
theorem array_kept {l : Segwit.Fields} {cost : Nat}
    (b : Stage p H Set.layout rs sp g depth I start first l cost m)
    (source : Source p H ⟨sp, depth, Set.layout.top⟩ first src (24 * n))
    (far : Clear rs src (24 * n)) (lt : i < n) : Copied m first src src i := by
  have clear : Clear (rs ++ Set.layout.area sp) src (24 * n) := fun r mem =>
    (List.mem_append.mp mem).elim (far r) (b.kept.clear source r)
  have part (off : Nat) (le : off + 8 ≤ 24) :
      readLE m (src + word (24 * i) + BitVec.ofNat 64 off) 8 =
        readLE first (src + word (24 * i) + BitVec.ofNat 64 off) 8 := by
    rw [Set.shift]
    exact b.effect.read (source.2.1.field _ _ (by omega))
      fun r mem => (clear r mem).field _ _ (by omega)
  have front := part 0 (by decide)
  rw [show src + word (24 * i) + BitVec.ofNat 64 0 = src + word (24 * i) from
    BitVec.add_zero _] at front
  exact ⟨by simpa using front, part 8 (by decide), part 16 (by decide)⟩

/-- With a free row in the table, the second half of a pass appends the header. -/
theorem Pass.append {ptr len room : Word}
    (b : Stage p H Set.layout rs sp g depth I start first (Set.saved (vm + 288) src link n)
      (fee + (cap - 1003) * rate) s.mem)
    (t : Tabled p H ⟨sp, depth, Set.layout.top⟩ I first rs vm main cap s.mem)
    (code : Linked p I start (Set.here, btcdAMD64SetStack)) (user : Canonical p)
    (tables : Opcodes p I start) (mine : (vm + 288, 24) ∈ rs) (bound : cap = 1003 ∨ cap ≤ 2 * n)
    (free : i < cap) (small : n < 2 ^ 29) (run : Runs (Set.here + 237) sp g s)
    (regs : s.regs 0 = word i ∧ s.regs 1 = word n ∧ s.regs 2 = vm + 288 ∧ s.regs 6 = src)
    (row : s.regs 3 = word (i + 1) ∧ s.regs 12 = main ∧ s.regs 10 = ptr ∧ s.regs 11 = len ∧
      s.regs 8 = room)
    (header : SliceAt first (src + word (24 * i)) ptr len room)
    (copies : ∀ x, x < i → Copied s.mem first main src x) :
    CheckedArrives p s fun u => Pass p H sp g depth I start first rs vm src link n rate fee main cap
      (i + 1) u := by
  refine arrives_mono (Set.appends b code user tables run regs.1 regs.2.1 regs.2.2.1 regs.2.2.2
    row.1 row.2.1 row.2.2.1 row.2.2.2.1 row.2.2.2.2 t.header mine t.table (by omega)
    (t.place.imp_left And.left))
    fun u ⟨run, regs, b, m1, eq, slice, writes, grown⟩ => ?_
  have off {k : Nat} (o : Nat) (fits : o + k ≤ 24) :
      Clear [(main + word (24 * i), 24)] (vm + 288 + word o) k := .single
    ((t.apart.field (24 * i) 24 (by omega)).flip.field o k fits)
  have low : vm + 288 + word 0 = vm + 288 := BitVec.add_zero _
  have mid : vm + 288 + word 8 = vm + 296 := BitVec.add_assoc _ _ _
  have high : vm + 288 + word 16 = vm + 304 := BitVec.add_assoc _ _ _
  have one := writes.read (off (k := 8) 0 (by decide))
  have two := writes.read (off (k := 8) 8 (by decide))
  have three := writes.read (off (k := 8) 16 (by decide))
  rw [low] at one
  rw [mid] at two
  rw [high] at three
  subst eq
  refine ⟨b, t.after grown (one.trans ?_) (three.trans ?_), bound, run, regs, ⟨free, two.trans
    (Scan.read_eight _ _ _)⟩, fun x lt => ?_⟩
  · exact (DisjointRead.atOffsets vm (show ∀ i : Fin 8, 8 ≤ _ by decide)).read_store _ _
  · exact (DisjointRead.atOffsets vm (show ∀ i : Fin 8, 8 ≤ _ by decide)).read_store _ _
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
  · have stored : Changes [(vm + 288, 24), (main + word (24 * i), 24)] s.mem
        (Btcd.RiscV.storeLE 8 s.mem (vm + 296) (word (i + 1))) :=
      .store (off := 8) (.head _) (by decide) mid.symm _ _
    refine (copies x lt).spared (stored.trans (writes.mono fun r mem => .tail _ mem))
      fun r mem => ?_
    have big := t.table.read.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact t.apart.field (24 * x) 24 (by omega)
    · exact slots_apart (by omega) (by omega)
  · obtain ⟨h1, h2, h3⟩ := header
    exact ⟨slice.1.trans (by simpa using h1.symm), slice.2.1.trans h2.symm, slice.2.2.trans h3.symm⟩

/-- Every pass appends one header. If the table is full, it moves to a longer one. -/
theorem Pass.next (h : Pass p H sp g depth I start first rs vm src link n rate fee main cap i s)
    (code : Linked p I start (Set.here, btcdAMD64SetStack)) (user : Canonical p)
    (tables : Opcodes p I start) (grows : GrowsRows p lib H d)
    (body : Linked p I start (btcdAMD64GrowSliceBase, btcdAMD64GrowSlice))
    (type : Constant p I start (GoElement.bytes.base, GoElement.bytes.image))
    (price : RowPrice H rate) (rich : fee + 3 * n * rate ≤ H.room first) (deep : 8 + d ≤ depth)
    (mine : (vm + 288, 24) ∈ rs) (used : Span (H.live first) (vm + 288) 24)
    (source : Source p H ⟨sp, depth, Set.layout.top⟩ first src (24 * n))
    (far : Clear rs src (24 * n)) (lt : i < n) (small : n < 2 ^ 29) :
    Served p lib (fun u => ∃ main cap, Pass p H sp g depth I start first rs vm src link n rate fee
      main cap (i + 1) u) s := by
  obtain ⟨b, t, bound, run, ⟨r0, r1, r2, r6⟩, ⟨most, count⟩, copies⟩ := h
  have header := array_kept b source far lt
  obtain ⟨j, rfl⟩ : ∃ j, n = i + (j + 1) := ⟨n - i - 1, by omega⟩
  have slot : Source p H ⟨sp, depth, Set.layout.top⟩ s.mem (src + word (24 * i)) 24 :=
    (part_source source (24 * i) 24 (by omega)).grown b.effect.grown
  by_cases free : i < cap
  · refine .block (arrives_bind (Set.load b.kept code user run r0 r1 r2 r6 (by omega)
      (t.items (by omega)) free count slot) fun v ⟨run, regs, row, same⟩ => ?_)
      fun u done => .done ⟨main, cap, done⟩
    rw [← same] at b t copies
    exact Pass.append b t code user tables mine bound free small run regs row
      ⟨by simpa using header.1.symm, header.2.1.symm, header.2.2.symm⟩ copies
  obtain rfl : cap = i := by omega
  have low : vm + 288 + 8 = vm + 296 := BitVec.add_assoc _ _ _
  have high : vm + 288 + 16 = vm + 304 := BitVec.add_assoc _ _ _
  have field (off : Nat) (fits : off + 8 ≤ 24) := user.read (t.part off fits).read
  refine .block (Set.look b.kept code user run r0 r1 r2 r6 (by omega)
    ⟨by simpa [word] using field 0 (by decide), t.words.1⟩
    ⟨field 8 (by decide), by rw [low]; exact count⟩
    ⟨field 16 (by decide), by rw [high]; exact t.words.2⟩ slot.1)
    fun v ⟨run, ⟨v0, v9, v3, v12, v10, v11, v8⟩, same⟩ => ?_
  rw [← same] at b t copies count
  refine .block (Set.asks b.kept code user (by omega) run v0 v9 v3 v12 v10 v11 v8)
    fun w ⟨m, k, at_, w0, sizes, w6⟩ => ?_
  have left := b.effect.grown.room
  have large := t.large
  have rows : Source p H ⟨sp, depth, Set.layout.top⟩ m main (24 * cap) :=
    .owned (t.table.after k.effect.grown)
  refine grow_rows grows k at_ body deep (by decide) type w0 sizes large (by omega) w6 rows
    (fun k le => ?_) (of_decide_eq_true rfl) (by decide)
    fun x cap' run k2 x3 x1 own moved => ?_
  · have one := price.2 k
    have two : (cap - 1003) * rate + (k + 1) * rate ≤ 3 * (cap + (j + 1)) * rate := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have cost := price.1 cap cap' large moved.size.1 moved.size.2
  have total : (cap - 1003) * rate + (cap' - cap) * rate = (cap' - 1003) * rate := by
    rw [← Nat.add_mul]
    have := moved.size.1
    congr 1
    omega
  have b2 := (b.turn k2).weaken (more := fee + (cap' - 1003) * rate) (by omega)
  have header2 := (t.header.after k2.effect.grown)
  refine .block (Set.renews b2 code user tables run rfl x3 x1 header2 mine)
    fun y ⟨run, regs, row, b3, words, effect⟩ => ?_
  have fresh := moved.fresh.before (b.effect.grown.trans k.effect.grown)
  have t2 : Tabled p H ⟨sp, depth, Set.layout.top⟩ I first rs vm (x.regs 0) cap' y.mem :=
    .renew header2 fresh own moved.lined used (by have := moved.size.1; omega) effect.grown
      ⟨words.1, words.2.1⟩
  have old : Source p H ⟨sp, depth, Set.layout.top⟩ v.mem main (24 * cap) := .owned t.table
  have away : Clear [(vm + 288, 24)] (x.regs 0) (24 * cap') := .single t2.apart
  refine .block (Pass.append b3 t2 code user tables mine (by have := moved.size.2; omega)
    (by have := moved.size.1; omega) small run regs row
    ⟨by simpa using header.1.symm, header.2.1.symm, header.2.2.symm⟩ fun z lt => ?_)
    fun u done => .done ⟨_, _, done⟩
  have one : Copied x.mem v.mem (x.regs 0) main z := (moved.row lt).from
    (fun off n fits => k.word (part_source old off n fits)) (by omega)
  refine (one.through (copies z lt)).stays (n := 24 * cap') (fun off n fits => ?_)
    (by have := moved.size.1; omega)
  exact effect.read (own.safe.field off n fits) (away.field off n fits)

end BtcLean.Impl.ISA.X86.PayToHash
