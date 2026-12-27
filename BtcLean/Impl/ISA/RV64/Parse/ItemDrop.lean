import BtcLean.Impl.ISA.RV64.Parse.ItemBatch
import BtcLean.Impl.ISA.RV64.Parse.ItemShift
import BtcLean.Impl.ISA.RV64.Parse.RowsGrow

/-!
  # The end of a request for a larger block in Core's witness reader on RV64

  Checked claims:
  * `itemDrop`: the function returns the old block, if there was one, and sets
    the header for the new block.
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

/-- The vector has a block for the whole batch. The code jumps back to the test
that starts the batch. -/
def ItemsGrown (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal : Nat) (bs : List UInt8)
    (c : Nat) (xs : List (CountedList UInt8)) (k : Nat) (rest : List UInt8) (t : State) : Prop :=
  ∃ e, ItemsAt p lib H cell kind v r m a b h size n goal bs e goal (c + units (24 * goal)) xs k
      rest t.mem ∧ t.pc = coreRV64ReadTxBase + 862#64 ∧
    ItemRegs r h (put t.regs 26 5000000#64) ∧ t.regs 18 = BitVec.ofNat 64 (24 * xs.length) ∧
    t.regs 21 = e + BitVec.ofNat 64 (24 * xs.length)

set_option maxRecDepth 65536 in
/-- The stores to the header. The old block is `gone` if there was one. -/
theorem itemHeader {m3 : Memory} {gone : List (Word × Nat)}
    (site : ReaderSite p r a b h size 4992 24) (owns : ReaderOwns H r a b h size 4992 24 m)
    (s : ItemsAt p lib H cell kind v r m a b h size n goal bs d cap c xs k rest heap)
    (fits : xs.length ≤ cap) (more : cap < goal) (env : ParseHost p lib H cell kind v m3)
    (grant : H.Grant [(r 2 - 4992#64, 4624)] heap m1 (24 * goal) e)
    (shift : Changes [(e, 24 * goal)] m1 m2) (moved : Copy m1 m2 e d (24 * xs.length))
    (old : ∀ q ∈ gone, q = (d, 24 * cap) ∧ 0 < 24 * cap)
    (freed : Since H gone [(r 2 - 4992#64, 4624)] 0 m2 m3) (locals : ItemLocals r n goal m m3)
    (regs : ItemRegs r h (put u 26 5000000#64)) (u8 : u 8 = e)
    (u9 : u 9 = BitVec.ofNat 64 (24 * goal)) (u18 : u 18 = BitVec.ofNat 64 (24 * xs.length)) :
    Leads p lib ⟨coreRV64ReadTxBase + 1518#64, u, m3⟩
      (ItemsGrown p lib H cell kind v r m a b h size n goal bs c xs k rest) := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u22, u23, u24, u25, kept⟩ := regs.held
  have code' := code .readTx
  rv_run code' 1518 862
  refine leads_pause (known := fun out => Changes [(h, 24)] m3 out ∧ readLE out h 8 = e ∧
    readLE out (h + 8#64) 8 = e + BitVec.ofNat 64 (24 * xs.length) ∧
    readLE out (h + 16#64) 8 = e + BitVec.ofNat 64 (24 * goal) ∧
    ParseHost p lib H cell kind v out)
    ⟨by region, by rv_fact, by rv_fact, by rv_fact; exact BitVec.add_comm _ _, env⟩
    fun out ⟨stored, first, last, stop, env⟩ => ?_
  have low : Part (r 2 - 4992#64, 4624) (r 2 - 4992#64, 4872) := .head (by decide)
  have grown := RowsLoop.grow (s := s.rows) site owns rfl (by decide) fits more.le
    (show 0 < 24 * goal by omega) env (grant_parts grant (by simpa using low))
    (changes_parts shift (by simpa using .inl .refl)) (fun i lt => .copy (copy_row lt moved)) old
    (freed.parts (by simpa using low)) stored first last stop
  exact .done ⟨e, ⟨grown, locals.copied (changes_copy stored (by simpa using by region))⟩, rfl,
    ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by
      dsimp only
      rv_keeps⟩, by rv_fact, by rv_fact⟩

set_option maxRecDepth 65536 in
/-- The return of the old block and the stores to the header. -/
theorem itemDrop (site : ReaderSite p r a b h size 4992 24)
    (owns : ReaderOwns H r a b h size 4992 24 m)
    (s : ItemsAt p lib H cell kind v r m a b h size n goal bs d cap c xs k rest heap)
    (fits : xs.length ≤ cap) (more : cap < goal) (env : ParseHost p lib H cell kind v m2)
    (grant : H.Grant [(r 2 - 4992#64, 4624)] heap m1 (24 * goal) e)
    (shift : Changes [(e, 24 * goal)] m1 m2) (moved : Copy m1 m2 e d (24 * xs.length))
    (regs : ItemRegs r h (put u 26 5000000#64)) (u12 : u 12 = d) (u8 : u 8 = e)
    (u9 : u 9 = BitVec.ofNat 64 (24 * goal)) (u18 : u 18 = BitVec.ofNat 64 (24 * xs.length)) :
    Leads p lib ⟨coreRV64ReadTxBase + 1500#64, u, m2⟩
      (ItemsGrown p lib H cell kind v r m a b h size n goal bs c xs k rest) := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u22, u23, u24, u25, kept⟩ := regs.held
  have code' := code .readTx
  have shifted := Since.changes shift (by simpa using grant.owned)
  have grown :=
    (Since.grant grant).trans shifted (by simp) (by simpa using .inr (unused_grant grant))
  have used := s.rows.since.owned owns.stack
  have locals2 := s.locals.copied (grown.copy (taken_part used (by region))
    (by simpa using by region))
  rv_run code'
  refine leads_branch (fun none => ?_) fun some => ?_
  · have zero : 24 * cap = 0 := s.rows.block.live.elim (·.1) fun live => absurd none live.2.2
    exact itemHeader (gone := []) site owns s fits more env grant shift moved (by simp) .refl
      locals2 regs u8 u9 u18
  · obtain ⟨pos, live, _⟩ := s.rows.block.live.resolve_left fun no => some no.2
    have full : readLE m2 (h + 16#64) 8 = d + BitVec.ofNat 64 (24 * cap) := by
      have copy := grown.copy (taken_part (s.rows.since.owned owns.object) (b := h + 16#64)
        (k := 8) (by region)) (by simpa using by region)
      have stop : readLE heap (h + 16#64) 8 = d + BitVec.ofNat 64 (24 * cap) := s.rows.stop
      rv_fact
    have pos : 0 < 24 * cap := pos
    have live2 := grown.blocks d (24 * cap) pos some live (by simp)
    have low : d.toNat + 24 * cap < 2 ^ 63 := s.rows.block.low
    rv_run code'
    rw [add_sub_cancel_word]
    rv_heap (leads_delete (n := 24 * cap) heaps (small := by omega)) with
      q m3 same keeps ⟨r1, r2, r3, r4⟩
    have freed := Since.release ⟨r1, r2, r3, r4⟩
    have apart : Apart (d, 24 * cap) (r 2 - 4992#64, 4992) := s.rows.block.apart owns.stack
    have locals3 := locals2.copied (keeps_copy (n := 248) freed.keeps
      (grown.owned (taken_part used (by region))) (by
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq]
        exact ⟨by region, by region⟩))
    exact itemHeader (gone := [(d, 24 * cap)]) site owns s fits more env grant shift moved
      (by simpa using pos) (freed.parts (by simpa using by region)) locals3
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
      (by rv_fact) (by rv_fact) (by rv_fact)

end BtcLean.Impl.ISA.RV64.Parse
