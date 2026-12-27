import BtcLean.Impl.ISA.RV64.GrowRows
import BtcLean.Impl.ISA.RV64.ParseWrongFrame
import BtcLean.Impl.ISA.RV64.SetStackLongBlocks

/-!
  # One pass of the loop of setStack on RV64

  The table of the main stack has room for 1,003 items. For more items setStack
  asks growslice for longer tables on the way.

  Checked claims:
  * The headers of the given array keep their bytes during the loop.
  * Every pass appends one header, also if the table is full. The heap that the
    loop takes grows linearly with the number of rows.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Refill

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.ScriptHash (word_bytes)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The loop has appended `i` of the `n` headers of the array at `src`. -/
structure Pass (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (rs : List (Word × Nat)) (st src link : Word) (n rate fee : Nat)
    (main : Word) (cap i : Nat) (s : State) : Prop where
  /-- The frame. Each new row has its price, and the first part costs `fee`. -/
  stage : Stage p H layout rs sp g depth I start first (saved st src link n)
    (fee + (cap - 1003) * rate) s.mem
  /-- The table. -/
  tabled : Tabled p H ⟨sp, depth, layout.top⟩ I first rs st main cap s.mem
  /-- It is not much longer than necessary. -/
  bound : cap ≤ 1003 + 2 * n
  /-- The head of the loop. -/
  run : Runs (here + 70) sp g s
  /-- The registers. -/
  held : Held st src n i s.regs
  /-- The length of the stack. -/
  count : i ≤ cap ∧ readLE s.mem (st + 8) 8 = word i
  /-- The headers so far. -/
  copies : ∀ x, x < 24 * i → s.mem (main + word x) = first (src + word x)

variable {p : Permissions} {lib : Library} {H : GoHeap}
  {sp g link st main src a b ptr len room : Word}
  {depth d n cap i rate fee cost : Nat} {I : Word → Prop} {start first m heap : Memory} {s : State}
  {rs : List (Word × Nat)} {l : Segwit.Fields}

/-- Equal words at two places have equal bytes. -/
theorem moved_bytes (same : readLE heap a 8 = readLE m b 8) (j : Nat) (lt : j < 8) :
    heap (a + word j) = m (b + word j) := by
  have shift (x : Word) : a + x - a + b = b + x := by
    rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.add_comm]
  have read : readLE (fun x => m (x - a + b)) a 8 = readLE m b 8 :=
    ScriptStack.read_moved fun i _ => congrArg m (shift (word i))
  exact (word_bytes (same.trans read.symm) j lt).trans (congrArg m (shift (word j)))

/-- A row with three equal words has equal bytes. -/
theorem moved_row (one : readLE heap a 8 = readLE m b 8)
    (two : readLE heap (a + 8) 8 = readLE m (b + 8) 8)
    (three : readLE heap (a + 16) 8 = readLE m (b + 16) 8) (j : Nat) (lt : j < 24) :
    heap (a + word j) = m (b + word j) := by
  have at_ (c : Word) (off : Nat) (le : off ≤ j) : c + word j = c + word off + word (j - off) := by
    rw [BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add, Nat.add_sub_cancel' le]
  rcases Nat.lt_or_ge j 8 with low | low
  · exact moved_bytes one j low
  rcases Nat.lt_or_ge j 16 with mid | mid
  · rw [at_ a 8 low, at_ b 8 low]
    exact moved_bytes two (j - 8) (by omega)
  rw [at_ a 16 mid, at_ b 16 mid]
  exact moved_bytes three (j - 16) (by omega)

/-- The headers of the array keep their bytes. -/
theorem array_kept (b' : Stage p H layout rs sp g depth I start first l cost m)
    (source : Source p H ⟨sp, depth, layout.top⟩ first src (24 * n)) (far : Clear rs src (24 * n))
    (x : Nat) (lt : x < 24 * n) : m (src + word x) = first (src + word x) :=
  source.still b'.effect (fun r mem => (List.mem_append.mp mem).elim (far r)
    (b'.kept.clear source r)) x lt

/-- The headers of an array as words. -/
theorem header_words (same : ∀ x, x < 24 * n → m (src + word x) = first (src + word x))
    (lt : i < n) : readLE m (slot src i) 8 = readLE first (slot src i) 8 ∧
      readLE m (slot src i + 8) 8 = readLE first (slot src i + 8) 8 ∧
      readLE m (slot src i + 16) 8 = readLE first (slot src i + 16) 8 := by
  have part (off : Nat) (fits : off + 8 ≤ 24) :
      readLE m (slot src i + word off) 8 = readLE first (slot src i + word off) 8 := by
    refine ScriptStack.read_moved fun j hj => ?_
    have eq := same (24 * i + off + j) (by omega)
    rwa [word, BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at eq
  have one := part 0 (by decide)
  rw [show slot src i + word 0 = slot src i from BitVec.add_zero _] at one
  exact ⟨one, part 8 (by decide), part 16 (by decide)⟩

/-- With a free row in the table, the second half of a pass appends the header. -/
theorem Pass.append (b : Stage p H layout rs sp g depth I start first (saved st src link n)
      (fee + (cap - 1003) * rate) s.mem)
    (t : Tabled p H ⟨sp, depth, layout.top⟩ I first rs st main cap s.mem)
    (code : Linked p I start (here, btcdRV64SetStack)) (quiet : Quiet p I start)
    (mine : (st, 24) ∈ rs) (bound : cap ≤ 1003 + 2 * n) (free : i < cap)
    (run : Runs (here + 188) sp g s) (held : Held st src n i s.regs)
    (next : Next main ptr len room i s.regs)
    (header : ptr = readLE first (slot src i) 8 ∧ len = readLE first (slot src i + 8) 8 ∧
      room = readLE first (slot src i + 16) 8)
    (copies : ∀ x, x < 24 * i → s.mem (main + word x) = first (src + word x)) :
    CheckedArrives p s fun u => Pass p H sp g depth I start first rs st src link n rate fee main cap
      (i + 1) u := by
  obtain ⟨u, path, run, held, b, t', count, row, spent⟩ :=
    appends b t code quiet run held next mine free
  refine ⟨u, path, b, t', bound, run, held, ⟨free, count⟩, fun x lt => ?_⟩
  rcases Nat.lt_or_ge x (24 * i) with low | high
  · refine (spent.kept _ (t.table.safe.2 x (by omega)) fun r mem => ?_).trans (copies x low)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ((t.apart.flip.field 8 8 (by decide)).flip) x (by omega)
    · have := t.table.read.1
      dsimp only
      simp only [slot, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  · have eq := moved_row (row.1.trans header.1) (row.2.1.trans header.2.1)
      (row.2.2.trans header.2.2) (x - 24 * i) (by omega)
    have at_ (c : Word) : slot c i + word (x - 24 * i) = c + word x := by
      rw [slot, BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add, Nat.add_sub_cancel' high]
    rwa [at_, at_] at eq

/-- Every pass appends one header. If the table is full, it moves to a longer one. -/
theorem Pass.next (h : Pass p H sp g depth I start first rs st src link n rate fee main cap i s)
    (code : Linked p I start (here, btcdRV64SetStack)) (quiet : Quiet p I start)
    (grows : GrowsRows p lib H d)
    (jump : Linked p I start (btcdRV64GrowSliceTrampolineBase, btcdRV64GrowSliceTrampoline))
    (body : Linked p I start (btcdRV64GrowSliceBase, btcdRV64GrowSlice))
    (type : Constant p I start (btcdRV64ByteSliceTypeBase, btcdRV64ByteSliceType))
    (price : RowPrice H rate) (rich : fee + 3 * n * rate ≤ H.room first) (deep : d ≤ depth)
    (mine : (st, 24) ∈ rs) (used : Span (H.live first) st 24)
    (source : Source p H ⟨sp, depth, layout.top⟩ first src (24 * n)) (lined : src.toNat % 8 = 0)
    (far : Clear rs src (24 * n)) (lt : i < n) (small : n < 2 ^ 29) :
    Served p lib (fun u => ∃ main cap, Pass p H sp g depth I start first rs st src link n rate fee
      main cap (i + 1) u) s := by
  obtain ⟨b, t, bound, run, held, ⟨most, count⟩, copies⟩ := h
  have header := header_words (array_kept b source far) lt
  refine .block (looks b t code run held lt (by omega) (by omega) count
    (source.1.field (24 * i) 24 (by omega)) lined) fun v ⟨run, held, v12, next, same⟩ => ?_
  rw [← same] at b t copies count
  by_cases free : i < cap
  · rw [ite_eq_left free] at run
    exact .block (Pass.append b t code quiet mine bound free run held next header copies)
      fun u done => .done ⟨main, cap, done⟩
  rw [ite_eq_right free] at run
  obtain rfl : cap = i := by omega
  have large := t.large
  refine .block (asks b code run held v12 next) fun w ⟨m, b2, k, at_, w10, sizes, w14⟩ => ?_
  have rows : Source p H ⟨sp, depth, layout.top⟩ m main (24 * cap) :=
    .owned (t.table.after k.effect.grown)
  refine grow_rows grows b2 at_ jump body deep (by decide) type w10 sizes large (by omega) w14 rows
    t.lined.2 (fun k le => ?_) (of_decide_eq_true rfl) (by decide)
    fun x cap' run b3 x11 x12 own moved more => ?_
  · have one := price.2 k
    have two : (cap - 1003) * rate + (k + 1) * rate ≤ 3 * n * rate := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have cost := price.1 cap cap' large moved.size.1 moved.size.2
  have total : (cap - 1003) * rate + (cap' - cap) * rate = (cap' - 1003) * rate := by
    rw [← Nat.add_mul]
    have := moved.size.1
    congr 1
    omega
  have b3 := b3.weaken (more := fee + (cap' - 1003) * rate) (by omega)
  have header3 := (t.header.after k.effect.grown).after more
  refine .block (renews b3 code quiet run rfl x11 x12 header3 t.lined.1 mine)
    fun y ⟨run, held, row, b4, words, effect⟩ => ?_
  have size := moved.size
  have fresh := moved.fresh.before (b.effect.grown.trans k.effect.grown)
  have t4 : Tabled p H ⟨sp, depth, layout.top⟩ I first rs st (x.regs 10) cap' y.mem :=
    .renew header3 t.lined.1 fresh own moved.lined used (by omega) effect.grown
      ⟨words.1, words.2.1⟩
  have old : Source p H ⟨sp, depth, layout.top⟩ v.mem main (24 * cap) := .owned t.table
  refine .block (Pass.append b4 t4 code quiet mine (by omega) (by omega) run held row header
    fun z lt => ?_) fun u done => .done ⟨_, _, done⟩
  have one := effect.kept _ (own.safe.2 z (by omega)) fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact t4.apart z (by omega)
  exact one.trans ((moved.copied z lt).trans
    ((old.still k.effect (k.clear old) z lt).trans (copies z lt)))

end BtcLean.Impl.ISA.RV64.Method.Refill
