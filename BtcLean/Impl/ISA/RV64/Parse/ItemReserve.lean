import BtcLean.Impl.ISA.RV64.Parse.ItemDrop

/-!
  # Room for a batch of witness items in Core on RV64

  Checked claims:
  * `itemTest`: the test after a request leads to the first round of the batch.
  * `itemReserve`: the function requests a block for all items up to the end of
    the batch and moves the items that it has.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h d e : Word}
  {size n k c cap goal : Nat} {bs rest : List UInt8} {xs : List (CountedList UInt8)}
  {m heap m1 m2 : Memory} {r u : Nat → Word}

/-- The function is ready to read the next item of the batch. -/
def ItemsReady (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal : Nat) (bs : List UInt8)
    (c : Nat) (xs : List (CountedList UInt8)) (k : Nat) (rest : List UInt8) (t : State) : Prop :=
  ∃ e, ItemsAt p lib H cell kind v r m a b h size n goal bs e goal (c + units (24 * goal)) xs k
      rest t.mem ∧ t.pc = coreRV64ReadTxBase + 896#64 ∧ ItemRegs r h t.regs ∧
    t.regs 21 = e + BitVec.ofNat 64 (24 * xs.length)

set_option maxRecDepth 65536 in
/-- The test in front of the first round. -/
theorem itemTest (site : ReaderSite p r a b h size 4992 24)
    (owns : ReaderOwns H r a b h size 4992 24 m) (more : xs.length < goal)
    (small : 24 * goal < 2 ^ 63) (t : State)
    (s : ItemsGrown p lib H cell kind v r m a b h size n goal bs c xs k rest t) :
    Leads p lib t (ItemsReady p lib H cell kind v r m a b h size n goal bs c xs k rest) := by
  obtain ⟨pc, u, heap⟩ := t
  obtain ⟨e, ⟨s, locals⟩, at_, regs, u18, u21⟩ := s
  dsimp only at s locals at_ regs u18 u21
  subst at_
  have env := s.env
  have stack := site.stack
  have ⟨host, fail, heaps, code, known, rows, _, _, _⟩ := env
  have ⟨_, _, shown, fixed, inverse⟩ := rows.words
  have ⟨u2, u22, u23, u24, u25, kept⟩ := regs.held
  have ⟨limit, count, same⟩ := locals
  have used := s.since.owned owns.stack
  have code' := code .readTx
  rv_run code' 896
  rw [item_count (by omega), toNat_small (by omega), toNat_small (by omega),
    ite_eq_right (by omega)]
  refine leads_pause (known := fun out => Changes [(r 2 - 352#64, 8)] heap out ∧
    ParseHost p lib H cell kind v out) ⟨by region, env⟩ fun out ⟨stores, env⟩ => ?_
  have step := Since.changes (H := H) stores (by simpa using taken_part used (by region))
  exact .done ⟨e, ⟨s.still site owns rfl (by decide) more.le env
    (step.parts (by simpa using by region)), ⟨by rv_fact, by rv_fact, copy_keep same stores
      (by simpa using by region)⟩⟩, rfl, ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by
      dsimp only
      rv_keeps⟩, by rv_fact⟩

/-- The size of the block. -/
theorem item_size (g : Nat) : (BitVec.ofNat 64 g <<< 1 + BitVec.ofNat 64 g) <<< 3 =
    BitVec.ofNat 64 (24 * g) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

set_option maxRecDepth 65536 in
/-- The copy of the old items. The code has the new block at `e`. -/
theorem itemMove (site : ReaderSite p r a b h size 4992 24)
    (owns : ReaderOwns H r a b h size 4992 24 m)
    (s : ItemsAt p lib H cell kind v r m a b h size n goal bs d xs.length c xs k rest heap)
    (more : xs.length < goal) (small : 24 * goal ≤ largeLimit)
    (env : ParseHost p lib H cell kind v m1)
    (grant : H.Grant [(r 2 - 4992#64, 4624)] heap m1 (24 * goal) e)
    (regs : ItemRegs r h (put u 26 5000000#64)) (u10 : u 10 = e)
    (u9 : u 9 = BitVec.ofNat 64 (24 * goal)) (u18 : u 18 = BitVec.ofNat 64 (24 * xs.length)) :
    Leads p lib ⟨coreRV64ReadTxBase + 1462#64, u, m1⟩
      (ItemsReady p lib H cell kind v r m a b h size n goal bs c xs k rest) := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u22, u23, u24, u25, kept⟩ := regs.held
  have bound : 24 * goal ≤ 268435456 := small
  have new := unused_grant grant
  have first : readLE heap h 8 = d := s.rows.first
  have last : readLE heap (h + 8#64) 8 = d + BitVec.ofNat 64 (24 * xs.length) := s.rows.last
  have header := (Since.grant grant).copy (s.rows.since.owned owns.object)
    (by simpa using by region)
  have code' := code .readTx
  rv_run code'
  have low : d.toNat + 24 * xs.length < 2 ^ 63 := s.rows.block.low
  have some : 0 < 24 * goal := by omega
  obtain ⟨w, form⟩ : ∃ w, w = put (put (put (put (put u 17 (d + BitVec.ofNat 64 (24 * xs.length)))
    15 d) 14 e) 12 d) 8 e := ⟨_, rfl⟩
  have regs' : ItemRegs r h (put w 26 5000000#64) := by
    subst form
    exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
  have w8 : w 8 = e := by subst form; rv_fact
  have w9 : w 9 = BitVec.ofNat 64 (24 * goal) := by subst form; rv_fact
  have w12 : w 12 = d := by subst form; rv_fact
  have w14 : w 14 = e := by subst form; rv_fact
  have w15 : w 15 = d := by subst form; rv_fact
  have w17 : w 17 = d + BitVec.ofNat 64 (24 * xs.length) := by subst form; rv_fact
  have w18 : w 18 = BitVec.ofNat 64 (24 * xs.length) := by subst form; rv_fact
  rw [← form]
  clear form
  by_cases none : xs.length = 0
  · rw [ite_eq_left (by rw [none]; simp)]
    exact (itemDrop site owns s le_rfl more env grant .refl (by rw [none]; exact copy_zero) regs'
      w12 w8 w9 w18).bind (itemTest site owns more (by omega))
  · have ends := offsets_ne (b := d) (o := 0) (q := 24 * xs.length) (by omega) (by omega)
    rw [BitVec.add_zero] at ends
    rw [ite_eq_right ends]
    have source := s.rows.block.owned.toShown
    have target := (RowBlock.granted env.low s.rows.since grant some).owned
    have apart := new.apart s.rows.block.taken
    refine (itemShift (n := xs.length) (cap := goal) (b := d) (c := e) (start := m1) (u0 := w)
      (xs.length - 1) (i := 0) (by omega) env source target more.le (by omega) apart .refl
      (by simpa using copy_zero) (by simpa using w15) (by simpa using w14) w17
      fun _ _ => rfl).bind fun t done => ?_
    obtain ⟨pc, u1, m2⟩ := t
    obtain ⟨at_, shift, copied, held, env⟩ := done
    dsimp only at at_ shift copied held env
    subst at_
    change Keeps [2, 3, 4, 8, 9, 12, 17, 18, 22, 23, 24, 25] u1 w at held
    have ⟨w2, w22, w23, w24, w25, wk⟩ := regs'.held
    exact (itemDrop site owns s le_rfl more env grant shift copied
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
      (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)).bind
      (itemTest site owns more (by omega))

set_option maxRecDepth 65536 in
/-- The code before the first item of a batch. The block is full. -/
theorem itemReserve (site : ReaderSite p r a b h size 4992 24)
    (owns : ReaderOwns H r a b h size 4992 24 m)
    (s : ItemsAt p lib H cell kind v r m a b h size n goal bs d xs.length c xs k rest heap)
    (more : xs.length < goal) (small : 24 * goal ≤ largeLimit)
    (room : Room H heap (units (24 * goal))) (regs : ItemRegs r h (put u 26 5000000#64)) :
    Leads p lib ⟨coreRV64ReadTxBase + 822#64, u, heap⟩
      (ItemsReady p lib H cell kind v r m a b h size n goal bs c xs k rest) := by
  have env := s.rows.env
  have ⟨host, fail, heaps, code, known, rows, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨_, _, shown, fixed, inverse⟩ := rows.words
  have ⟨u2, u22, u23, u24, u25, kept⟩ := regs.held
  have ⟨limit, _, _⟩ := s.locals
  have first := s.rows.first
  have last : readLE heap (h + 8#64) 8 = d + BitVec.ofNat 64 (24 * xs.length) := s.rows.last
  have stop : readLE heap (h + 16#64) 8 = d + BitVec.ofNat 64 (24 * xs.length) := s.rows.stop
  have bound : 24 * goal ≤ 268435456 := small
  have code' := code .readTx
  rv_run code'
  rw [add_sub_cancel_word, item_count (by omega), toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun _ => ?_) fun no => absurd more no
  rv_run code'
  rw [item_size]
  have some : 0 < 24 * goal := by omega
  rv_heap (leads_new (n := 24 * goal) heaps) with q m1 same keeps
    ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
  exact itemMove site owns s more small env
    (grant_parts ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ (by simpa using by region))
    ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
    rfl (by rv_fact) (by rv_fact)

end BtcLean.Impl.ISA.RV64.Parse
