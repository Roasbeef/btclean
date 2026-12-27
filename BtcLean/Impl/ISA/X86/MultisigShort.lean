import BtcLean.Impl.ISA.MultisigFilled
import BtcLean.Impl.ISA.X86.MultisigRefuse

/-!
  # btcd's x86-64 opcodeCheckMultiSig on a stack that the Script rule refuses

  The opcode may first take many operands before it finds that one is missing or
  not allowed. The proof fills the operands that are missing with empty items,
  because the opcode never reads them.

  Checked claims:
  * On every stack without all operands the opcode returns an error that is not
    nil.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.Multisig (Bad Call Item Stock blank filled filled_get filled_length
  operandCost)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {I J C : Word → Prop} {sp : Word}
  {depth d n m fee parseFee hashFee checkFee : Nat} {c : Call} {start : Memory}
  {total need : Item} {ks tail items : List Item} {s : State}

/-- The engine is the same for other operands. -/
theorem Base.asks (env : Base p I c start) {keys sigs : List Item} :
    Base p I (c.asks total need keys sigs) start :=
  ⟨env.engine, env.fixed, env.lax, env.mode, env.tap, env.header⟩

/-- The entry is the same. -/
theorem Paused.asks {ops left cost : Nat} {l : Fields} {first heap : Memory}
    (h : Paused p H I sp depth c start first left ops cost l heap) {keys sigs : List Item} :
    Paused p H I sp depth (c.asks total need keys sigs) start first left ops cost l heap :=
  ⟨h.stage, h.lent, h.items, h.count⟩

/-- The return is the same. -/
theorem Refused.asks {cost : Nat} {keys sigs : List Item} {t : State}
    (h : Refused p H I sp depth (c.asks total need keys sigs) start cost t) (le : cost ≤ fee) :
    Refused p H I sp depth c start fee t :=
  have h := h.weaken le
  ⟨h.run, h.some, h.stage⟩

/-- From the entry to the end of the first loop, for a stack that starts with an
allowed number of keys and has `ks` below it. -/
theorem Paused.takes
    (h : Paused p H J sp depth c start start items.length c.ops 0 [(592, 8, c.back)] s.mem)
    (env : Base p J c start) (needs : Needs p lib H depth parseFee hashFee checkFee J start C)
    (stock : Stock p H ⟨sp, depth, layout.top⟩ I J c start items)
    (eq : items = c.total :: (ks ++ tail)) (one : ISA.Multisig.Reads c.total c.keys.length)
    (few : c.keys.length ≤ 20) (count : c.ops + c.keys.length ≤ 201)
    (le : ks.length ≤ c.keys.length)
    (order : ∀ i (lt : i < ks.length), c.keys.reverse[i]? = some ks[i])
    (run : Runs here (sp + word 592) c.thread s) (at_ : s.regs 6 = c.vm)
    (room : H.charge (24 * c.keys.length) ≤ H.room start) :
    Served p lib (fun t => ∃ table,
      Taking p H J sp depth c start start table (H.charge (24 * c.keys.length)) tail.length
        ks.length t ∧
      DisjointRead table (24 * c.keys.length) (sp + word 504) 32) s := by
  subst eq
  have onTotal := Stock.operand (front := []) stock
  refine (h.opened (left := (ks ++ tail).length) env needs few count onTotal one.decode run at_
    room).bind fun t ⟨table, taking, apart⟩ => ?_
  rw [List.length_append, Nat.add_comm] at taking
  have done := taking.more env needs few (by omega) fun i lt =>
    ⟨ks[i], by rw [Nat.zero_add]; exact order i lt, stock.nth (front := [c.total]) lt⟩
  rw [Nat.zero_add] at done
  exact Served.block done fun u taken => .done ⟨table, taken, apart⟩

variable
  (h : Paused p H J sp depth c start start items.length c.ops 0 [(592, 8, c.back)] s.mem)
  (env : Base p J c start) (needs : Needs p lib H depth parseFee hashFee checkFee J start C)
  (stock : Stock p H ⟨sp, depth, layout.top⟩ I J c start items)
  (write : Span p.writable c.vm 440) (code : PopCode p lib H d I start)
  (text : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (canonical : c.back.toNat < 2 ^ 47)
  (deep : 208 + d ≤ depth ∧ 272 ≤ depth)
  (run : Runs here (sp + word 592) c.thread s) (at_ : s.regs 6 = c.vm)
  (price : ∀ n m, m ≤ n → n ≤ 20 → operandCost H n m ≤ fee) (room : fee ≤ H.room start)

include h env needs stock write code text canonical deep run at_ price room

/-- The opcode refuses a stack with too few keys. -/
theorem Paused.short_keys (eq : items = total :: tail) (one : ISA.Multisig.Reads total n)
    (few : n ≤ 20) (count : c.ops + n ≤ 201) (lack : tail.length < n) :
    Served p lib (Refused p H I sp depth c start fee) s := by
  have size : (filled n tail).length = n := filled_length lack.le
  have pays := price n 0 (Nat.zero_le _) few
  unfold operandCost at pays
  refine ((h.asks (total := total) (need := blank) (keys := filled n tail) (sigs := [])).takes
    (ks := tail) (tail := []) env.asks needs stock.asks (by rw [eq, List.append_nil])
    (by rw [size]; exact one) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (fun i lt => filled_get lt) run at_ (by dsimp only; rw [size]; omega)).bind
    fun t ⟨table, taking, _⟩ => ?_
  exact (taking.lacks stock.asks write code.stack text canonical deep (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; rw [size]; omega)).mono fun u failed =>
    failed.asks (by dsimp only; rw [size]; omega)

/-- The opcode refuses a stack with too few signatures or without an extra
item. -/
theorem Paused.short_sigs (eq : items = total :: (ks ++ need :: tail))
    (one : ISA.Multisig.Reads total ks.length) (few : ks.length ≤ 20)
    (count : c.ops + ks.length ≤ 201)
    (two : ISA.Multisig.Reads need m) (less : m ≤ ks.length) (lack : tail.length ≤ m) :
    Served p lib (Refused p H I sp depth c start fee) s := by
  have size : ks.reverse.length = ks.length := List.length_reverse
  have more : (filled m tail).length = m := filled_length lack
  have pays := price ks.length m less few
  unfold operandCost at pays
  have env1 : Base p J (c.asks total need ks.reverse (filled m tail)) start := env.asks
  have stock1 : Stock p H ⟨sp, depth, layout.top⟩ I J (c.asks total need ks.reverse (filled m tail))
    start items := stock.asks
  refine ((h.asks (total := total) (need := need) (keys := ks.reverse)
    (sigs := filled m tail)).takes (ks := ks) (tail := need :: tail) env1 needs stock1 eq
    (by rw [size]; exact one) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (fun i lt => by dsimp only; rw [List.reverse_reverse]; exact List.getElem?_eq_getElem lt)
    run at_ (by dsimp only; rw [size]; omega)).bind fun t ⟨table, taking, apart⟩ => ?_
  subst eq
  have onNeed := Stock.operand (front := total :: ks) stock1
  refine (Taking.next (flags := .none) (first := start) (cost := H.charge (24 * ks.reverse.length))
    (by dsimp only [List.length_cons] at taking ⊢; rw [size] at taking ⊢; exact taking) env1 needs
    (by dsimp only; omega) onNeed (by dsimp only; rw [more]; exact two.decode) apart
    (by dsimp only; rw [size, more]; omega)).bind fun t ⟨sigs, filing⟩ => ?_
  rw [← Nat.zero_add tail.length] at filing
  refine (filing.more env1 needs (by dsimp only; omega)
    (by dsimp only; rw [List.length_nil]; omega) (fun i lt => ⟨tail[i], by
      rw [List.length_nil, Nat.zero_add]; exact filled_get lt, by
      have := Stock.nth (front := total :: (ks ++ [need])) (ks := tail) (tail := []) (i := i)
        (by simpa using stock1) lt
      exact this⟩) (by dsimp only; rw [size, more]; omega)).bind
    fun t ⟨recs, all, filed⟩ => ?_
  rw [List.length_nil, Nat.zero_add] at all
  have fee1 : recs.length * H.charge 32 ≤ m * H.charge 32 := Nat.mul_le_mul_right _ (by omega)
  by_cases last : tail.length = m
  · exact (filed.bare stock1 write code.stack text canonical deep (by dsimp only; omega)
      (by dsimp only; rw [size, more]; omega)).mono fun u failed =>
      failed.asks (by dsimp only; rw [size, more]; omega)
  exact (filed.lacks stock1 write code.stack text canonical deep (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; rw [size, more]; omega)).mono fun u failed =>
    failed.asks (by dsimp only; rw [size, more]; omega)

/-- The opcode refuses a stack without an allowed number of signatures. -/
theorem Paused.short_need (clear : DisjointRead c.main (24 * c.rows) (c.vm + 376) 8)
    (eq : items = total :: (ks ++ tail)) (one : ISA.Multisig.Reads total ks.length)
    (few : ks.length ≤ 20) (count : c.ops + ks.length ≤ 201)
    (bad : Bad (fun n => 0 ≤ n ∧ n ≤ ks.length) tail) :
    Served p lib (Refused p H I sp depth c start fee) s := by
  have size : ks.reverse.length = ks.length := List.length_reverse
  have pays := price ks.length 0 (Nat.zero_le _) few
  unfold operandCost at pays
  refine ((h.asks (total := total) (need := blank) (keys := ks.reverse) (sigs := [])).takes
    (ks := ks) (tail := tail) env.asks needs stock.asks eq (by rw [size]; exact one)
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (fun i lt => by dsimp only; rw [List.reverse_reverse]; exact List.getElem?_eq_getElem lt)
    run at_ (by dsimp only; rw [size]; omega)).bind fun t ⟨table, taking, _⟩ => ?_
  have stock1 : Stock p H ⟨sp, depth, layout.top⟩ I J (c.asks total blank ks.reverse []) start
      ((total :: ks) ++ tail) := by
    rw [List.cons_append, ← eq]; exact stock.asks
  exact (Taking.refuses (by rw [size]; exact taking) stock1 write clear code text canonical deep
    (by dsimp only; omega) (by rw [size]; exact bad) (by dsimp only; rw [size]; omega)).mono
    fun u failed => failed.asks (by dsimp only; rw [size]; omega)

end BtcLean.Impl.ISA.X86.Multisig
