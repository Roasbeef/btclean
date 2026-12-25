import BtcLean.Impl.ISA.RV64.MultisigRefuse
import BtcLean.Impl.ISA.RV64.MultisigTakeKeys
import BtcLean.Impl.ISA.RV64.MultisigTakeSigs
import BtcLean.Impl.ISA.RV64.MultisigBetween

/-!
  # btcd's RV64 opcodeCheckMultiSig on a stack that the Script rule refuses

  The opcode may first take many operands before it finds that one is missing or
  not allowed. The proof fills the operands that are missing with empty items,
  because the opcode never reads them.

  Checked claims:
  * On every stack without all operands the opcode returns an error that is not
    nil.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Bad Call Item Operand Reads Stock)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {I J : Word → Prop}
  {sp : Word} {depth n m k : Nat} {c : Call} {cur : SigParse.Cursor} {e fee : Nat}
  {script : List UInt8} {start : Memory} {total need x : Item} {front ks tail items : List Item}
  {s : State}

/-- The empty item. -/
def blank : Item := ⟨0, 0, []⟩

/-- The items of a list and then empty items, up to `n` items. The last one is
nearest to the top. -/
def filled (n : Nat) (items : List Item) : List Item :=
  (items ++ List.replicate (n - items.length) blank).reverse

theorem filled_length (le : items.length ≤ n) : (filled n items).length = n := by
  rw [filled, List.length_reverse, List.length_append, List.length_replicate]
  omega

theorem filled_get {i : Nat} (lt : i < items.length) :
    (filled n items).reverse[i]? = some items[i] := by
  rw [filled, List.reverse_reverse, List.getElem?_append_left lt, List.getElem?_eq_getElem lt]

/-- The operands that the opcode takes in a loop. -/
theorem _root_.BtcLean.Impl.ISA.Multisig.Stock.nth {a : StackArea}
    (h : Stock p H a I J c start (front ++ (ks ++ tail))) {i : Nat} (lt : i < ks.length) :
    Operand p J c.main start (tail.length + (ks.length - (i + 1))) ks[i] := by
  have split : front ++ (ks ++ tail) =
      (front ++ ks.take i) ++ ks[i] :: (ks.drop (i + 1) ++ tail) := by
    rw [List.append_assoc, ← List.cons_append, ← List.drop_eq_getElem_cons lt,
      ← List.append_assoc (ks.take i), List.take_append_drop]
  rw [split] at h
  have := h.operand
  rwa [List.length_append, List.length_drop, Nat.add_comm] at this

/-- The same call with other operands. -/
abbrev _root_.BtcLean.Impl.ISA.Multisig.Call.asks (c : Call) (total need : Item)
    (keys sigs : List Item) : Call :=
  { c with below := 0, dummy := blank, sigs := sigs, need := need, keys := keys, total := total }

/-- The limits hold for the other operands. -/
theorem Frame.asks {a : StackArea} (frame : Frame H S V e a c cur script) {keys sigs : List Item}
    (few : keys.length ≤ 20) (less : sigs.length ≤ keys.length)
    (count : c.ops + keys.length ≤ 201) :
    Frame H S V e a (c.asks total need keys sigs) cur script where
  even := frame.even
  engine := frame.engine
  free := frame.free
  deep := frame.deep
  hash := frame.hash
  fits := frame.fits
  small := frame.small
  counts := ⟨few, less⟩
  ops := count
  height := by
    rw [Call.items_length]
    dsimp only
    omega

/-- The engine is the same. -/
theorem Base.asks (env : Base p I c start) {keys sigs : List Item} :
    Base p I (c.asks total need keys sigs) start where
  engine := env.engine
  even := env.even
  fixed := env.fixed
  gap := env.gap
  lax := env.lax
  tap := env.tap
  header := env.header
  barrier := env.barrier
  data := env.data
  text := env.text

/-- The stack is the same. -/
theorem _root_.BtcLean.Impl.ISA.Multisig.Stock.asks {a : StackArea}
    (h : Stock p H a I J c start items) {keys sigs : List Item} :
    Stock p H a I J (c.asks total need keys sigs) start items :=
  ⟨h.stage, h.loaded, h.few, h.wide, h.rows⟩

/-- The entry is the same. -/
theorem Paused.asks_entry {d ops cost : Nat} {l : List (Nat × Word)} {heap : Memory}
    (h : Paused p H I sp depth c start d ops cost l heap) {keys sigs : List Item} :
    Paused p H I sp depth (c.asks total need keys sigs) start d ops cost l heap :=
  ⟨h.frame, h.words, h.items, h.count, h.grown, h.engine⟩

/-- The return is the same. -/
theorem Failed.asks {cost : Nat} {keys sigs : List Item} {t : State}
    (h : Failed p H I sp depth (c.asks total need keys sigs) start cost t) (le : cost ≤ fee) :
    Failed p H I sp depth c start fee t :=
  have h := h.raise le
  ⟨h.pc, h.stack, h.thread, h.outer, h.some, h.frame, h.grown⟩

/-- What the opcode takes from the heap before it calls the parser of a
signature, for `n` keys and `m` signatures. -/
def operandCost (H : GoHeap) (n m : Nat) : Nat :=
  H.charge (24 * n) + H.charge (8 * m) + m * H.charge 32 + H.charge 24 + H.charge 24

/-- From the entry to the end of the first loop, for a stack that starts with an
allowed number of keys and has `ks` below it. -/
theorem Paused.takes
    (h : Paused p H J sp depth c start items.length c.ops 0 [(600, c.outer)] s.mem)
    (env : Base p J c start) (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (stock : Stock p H ⟨sp, depth, 648⟩ I J c start items)
    (eq : items = c.total :: (ks ++ tail)) (one : Reads c.total c.keys.length)
    (le : ks.length ≤ c.keys.length)
    (order : ∀ i (lt : i < ks.length), c.keys.reverse[i]? = some ks[i])
    (pc : s.pc = btcdRV64OpCheckMultiSigBase) (back : s.regs 1 = c.back)
    (stack : s.regs 2 = sp + 600) (thread : s.regs 27 = c.thread) (self : s.regs 14 = c.vm)
    (room : H.charge (24 * c.keys.length) ≤ H.room start) (tables : MakesTables p lib H) :
    Served p lib (fun t => ∃ table,
      Taking p H J sp depth c start table c.keys.length (H.charge (24 * c.keys.length))
        tail.length ks.length t ∧
      DisjointRead table (24 * c.keys.length) (sp + word 520) 32) s := by
  subst eq
  have onTotal := Stock.operand (front := []) stock
  refine (h.begin env frame one.decode onTotal pc back stack thread self room tables).bind
    fun t ⟨table, taking, apart⟩ => ?_
  change Served p lib _ _
  rw [List.length_append, Nat.add_comm] at taking
  have done := taking.more env frame (by omega) fun i lt =>
    ⟨ks[i], by rw [Nat.zero_add]; exact order i lt, stock.nth (front := [c.total]) lt⟩
  rw [Nat.zero_add] at done
  exact .block done fun u taken => .done ⟨table, taken, apart⟩

variable
  (h : Paused p H J sp depth c start items.length c.ops 0 [(600, c.outer)] s.mem)
  (env : Base p J c start) (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
  (stock : Stock p H ⟨sp, depth, 648⟩ I J c start items)
  (code : PopCode (c.ground p H I start) lib) (boxes : Boxes p lib H)
  (tables : MakesTables p lib H)
  (pc : s.pc = btcdRV64OpCheckMultiSigBase) (back : s.regs 1 = c.back)
  (stack : s.regs 2 = sp + 600) (thread : s.regs 27 = c.thread) (self : s.regs 14 = c.vm)
  (price : ∀ n m, m ≤ n → n ≤ 20 → operandCost H n m ≤ fee) (room : fee ≤ H.room start)

include h env frame stock code tables pc back stack thread self price room

/-- The opcode refuses a stack with too few keys. -/
theorem Paused.short_keys (eq : items = total :: tail) (one : Reads total n) (few : n ≤ 20)
    (count : c.ops + n ≤ 201) (lack : tail.length < n) :
    Served p lib (Failed p H J sp depth c start fee) s := by
  have size : (filled n tail).length = n := filled_length lack.le
  have pays := price n 0 (Nat.zero_le _) few
  unfold operandCost at pays
  refine ((h.asks_entry (total := total) (need := blank) (keys := filled n tail)
    (sigs := [])).takes (ks := tail) (tail := []) env.asks (frame.asks (by omega) (Nat.zero_le _)
    (by omega)) stock.asks (by rw [eq, List.append_nil]) (by rw [size]; exact one)
    (by dsimp only; omega) (fun i lt => filled_get lt) pc back stack thread self
    (by dsimp only; rw [size]; omega) tables).bind fun t ⟨table, taking, _⟩ => ?_
  change Served p lib _ _
  exact (taking.lacks env.asks (frame.asks (by omega) (Nat.zero_le _) (by omega)) stock.asks code
    (by dsimp only; omega) (by dsimp only; rw [size]; omega)).mono fun u failed =>
    failed.asks (by dsimp only; rw [size]; omega)

/-- The opcode refuses a stack with too few signatures or without an extra
item. -/
theorem Paused.short_sigs (makes : GoType.Makes p lib H e)
    (eq : items = total :: (ks ++ need :: tail)) (one : Reads total ks.length)
    (few : ks.length ≤ 20) (count : c.ops + ks.length ≤ 201) (two : Reads need m)
    (less : m ≤ ks.length) (lack : tail.length ≤ m) :
    Served p lib (Failed p H J sp depth c start fee) s := by
  have size : ks.reverse.length = ks.length := List.length_reverse
  have more : (filled m tail).length = m := filled_length lack
  have pays := price ks.length m less few
  unfold operandCost at pays
  have env1 : Base p J (c.asks total need ks.reverse (filled m tail)) start := env.asks
  have frame1 : Frame H S V e ⟨sp, depth, 648⟩ (c.asks total need ks.reverse (filled m tail)) cur
    script := frame.asks (by omega) (by omega) (by omega)
  have stock1 : Stock p H ⟨sp, depth, 648⟩ I J (c.asks total need ks.reverse (filled m tail)) start
    items := stock.asks
  refine ((h.asks_entry (total := total) (need := need) (keys := ks.reverse)
    (sigs := filled m tail)).takes (ks := ks) (tail := need :: tail) env1 frame1 stock1 eq
    (by rw [size]; exact one) (by dsimp only; omega) (fun i lt => by
      dsimp only; rw [List.reverse_reverse]; exact List.getElem?_eq_getElem lt)
    pc back stack thread self (by dsimp only; rw [size]; omega) tables).bind
    fun t ⟨table, taking, apart⟩ => ?_
  change Served p lib _ _
  subst eq
  have onNeed := Stock.operand (front := total :: ks) stock1
  refine (Taking.next (flags := .none) (cost := H.charge (24 * ks.reverse.length))
    (by dsimp only [List.length_cons] at taking ⊢; rw [size] at taking ⊢; exact taking) env1 frame1
    (by dsimp only; rw [more]; exact two.decode) onNeed apart
    (by dsimp only; rw [size, more]; omega) tables).bind fun t ⟨sigs, filing⟩ => ?_
  change Served p lib _ _
  rw [← Nat.zero_add tail.length] at filing
  refine (filing.more env1 frame1 makes (by dsimp only; rw [List.length_nil]; omega)
    (fun i lt => ⟨tail[i], by
      rw [List.length_nil, Nat.zero_add]; exact filled_get lt, by
      have := Stock.nth (front := total :: (ks ++ [need])) (ks := tail) (tail := []) (i := i)
        (by simpa using stock1) lt
      exact this⟩) (by dsimp only; rw [size, more]; omega)).bind
    fun t ⟨recs, all, filed⟩ => ?_
  change Served p lib _ _
  rw [List.length_nil, Nat.zero_add] at all
  have fee1 : recs.length * H.charge 32 ≤ m * H.charge 32 := Nat.mul_le_mul_right _ (by omega)
  by_cases last : tail.length = m
  · exact (filed.bare env1 frame1 stock1 code (by dsimp only; omega)
      (by dsimp only; rw [size, more]; omega)).mono fun u failed =>
      failed.asks (by dsimp only; rw [size, more]; omega)
  exact (filed.lacks env1 frame1 stock1 code (by dsimp only; omega)
    (by dsimp only; rw [size, more]; omega)).mono fun u failed =>
    failed.asks (by dsimp only; rw [size, more]; omega)

include boxes

/-- The opcode refuses a stack without an allowed number of signatures. -/
theorem Paused.short_need (eq : items = total :: (ks ++ tail)) (one : Reads total ks.length)
    (few : ks.length ≤ 20) (count : c.ops + ks.length ≤ 201)
    (bad : Bad (fun n => 0 ≤ n ∧ n ≤ ks.length) tail) :
    Served p lib (Failed p H J sp depth c start fee) s := by
  have size : ks.reverse.length = ks.length := List.length_reverse
  have pays := price ks.length 0 (Nat.zero_le _) few
  unfold operandCost at pays
  refine ((h.asks_entry (total := total) (need := blank) (keys := ks.reverse)
    (sigs := [])).takes (ks := ks) (tail := tail) env.asks (frame.asks (by omega) (Nat.zero_le _)
    (by omega)) stock.asks eq (by rw [size]; exact one)
    (by dsimp only; omega) (fun i lt => by
      dsimp only; rw [List.reverse_reverse]; exact List.getElem?_eq_getElem lt)
    pc back stack thread self (by dsimp only; rw [size]; omega) tables).bind
    fun t ⟨table, taking, _⟩ => ?_
  change Served p lib _ _
  have stock1 : Stock p H ⟨sp, depth, 648⟩ I J (c.asks total blank ks.reverse []) start
      ((total :: ks) ++ tail) := by
    rw [List.cons_append, ← eq]; exact stock.asks
  exact (Taking.refuses (by rw [size]; exact taking) env.asks (frame.asks (by omega)
    (Nat.zero_le _) (by omega)) stock1 code boxes
    (by rw [size]; exact bad) (by dsimp only; rw [size]; omega)).mono fun u failed =>
    failed.asks (by dsimp only; rw [size]; omega)

end BtcLean.Impl.ISA.RV64.Multisig
