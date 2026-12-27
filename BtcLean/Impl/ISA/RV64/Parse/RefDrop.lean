import BtcLean.Impl.ISA.RV64.Parse.RefShift
import BtcLean.Impl.ISA.RV64.Parse.RefsAt
import BtcLean.Impl.ISA.RV64.Parse.RowsGrow

/-!
  # The end of a move of shared pointers in Core on RV64

  Checked claims:
  * `refDrop`: the function returns the old block and stores the new header.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h d e : Word}
  {size n k c cap goal : Nat} {bs rest : List UInt8} {xs : List Tx}
  {m heap m1 m2 : Memory} {r u : Nat → Word}

/-- The vector has a block for the whole batch. The code jumps back to the test
that starts the batch. -/
def RefGrown (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal : Nat) (bs : List UInt8)
    (c : Nat) (xs : List Tx) (k : Nat) (rest : List UInt8) (t : State) : Prop :=
  ∃ e, RefsAt p lib H cell kind v r m a b h size n bs e goal (c + units (16 * goal)) xs k rest
      t.mem ∧ t.pc = coreRV64ReadTxsBase + 208#64 ∧ RefRegs r h cell n goal t.regs ∧
    t.regs 25 = BitVec.ofNat 64 (16 * xs.length) ∧
    t.regs 8 = e + BitVec.ofNat 64 (16 * xs.length)

set_option maxRecDepth 65536 in
/-- The stores to the header. The old block is `gone` if there was one. -/
theorem refHeader {m3 : Memory} {gone : List (Word × Nat)}
    (site : ReaderSite p r a b h size 5120 24) (owns : ReaderOwns H r a b h size 5120 24 m)
    (s : RefsAt p lib H cell kind v r m a b h size n bs d cap c xs k rest heap)
    (fits : xs.length ≤ cap) (more : cap < goal) (env : ParseHost p lib H cell kind v m3)
    (grant : H.Grant [(r 2 - 5120#64, 5000)] heap m1 (16 * goal) e)
    (shift : Changes [(e, 16 * goal)] m1 m2) (moved : Copy m1 m2 e d (16 * xs.length))
    (old : ∀ q ∈ gone, q = (d, 16 * cap) ∧ 0 < 16 * cap)
    (freed : Since H gone [(r 2 - 5120#64, 5000)] 0 m2 m3)
    (regs : RefRegs r h cell n goal u)
    (u26 : u 26 = BitVec.ofNat 64 (16 * goal)) (u18 : u 18 = e)
    (u25 : u 25 = BitVec.ofNat 64 (16 * xs.length)) :
    Leads p lib ⟨coreRV64ReadTxsBase + 448#64, u, m3⟩
      (RefGrown p lib H cell kind v r m a b h size n goal bs c xs k rest) := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u9, u19, u20, u21, u22, u23, u24, kept⟩ := regs
  have code' := code .readTxs
  rv_run code' 448 208
  refine leads_pause (known := fun out => Changes [(h, 24)] m3 out ∧ readLE out h 8 = e ∧
    readLE out (h + 8#64) 8 = e + BitVec.ofNat 64 (16 * xs.length) ∧
    readLE out (h + 16#64) 8 = e + BitVec.ofNat 64 (16 * goal) ∧
    ParseHost p lib H cell kind v out)
    ⟨by region, by rv_fact, by rv_fact, by rv_fact; exact BitVec.add_comm _ _, env⟩
    fun out ⟨stored, first, last, stop, env⟩ => ?_
  have grown := RowsLoop.grow (s := s) site owns rfl (by decide) fits more.le
    (show 0 < 16 * goal by omega) env grant
    (changes_parts shift (by simpa using .inl .refl)) (fun i lt => .copy (copy_row lt moved)) old
    freed stored first last stop
  exact .done ⟨e, grown, rfl, ⟨by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by
      dsimp only
      rv_keeps⟩, by rv_fact, by rv_fact⟩

set_option maxRecDepth 65536 in
/-- The return of the old block and the stores to the header. -/
theorem refDrop (site : ReaderSite p r a b h size 5120 24)
    (owns : ReaderOwns H r a b h size 5120 24 m)
    (s : RefsAt p lib H cell kind v r m a b h size n bs d cap c xs k rest heap)
    (fits : xs.length ≤ cap) (more : cap < goal) (env : ParseHost p lib H cell kind v m2)
    (grant : H.Grant [(r 2 - 5120#64, 5000)] heap m1 (16 * goal) e)
    (shift : Changes [(e, 16 * goal)] m1 m2) (moved : Copy m1 m2 e d (16 * xs.length))
    (regs : RefRegs r h cell n goal u) (u11 : u 11 = d)
    (u26 : u 26 = BitVec.ofNat 64 (16 * goal)) (u18 : u 18 = e)
    (u25 : u 25 = BitVec.ofNat 64 (16 * xs.length)) :
    Leads p lib ⟨coreRV64ReadTxsBase + 430#64, u, m2⟩
      (RefGrown p lib H cell kind v r m a b h size n goal bs c xs k rest) := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u9, u19, u20, u21, u22, u23, u24, kept⟩ := regs
  have code' := code .readTxs
  have shifted := Since.changes shift (by simpa using grant.owned)
  have grown :=
    (Since.grant grant).trans shifted (by simp) (by simpa using .inr (unused_grant grant))
  rv_run code'
  refine leads_branch (fun none => ?_) fun some => ?_
  · have zero : 16 * cap = 0 := s.block.live.elim (·.1) fun live => absurd none live.2.2
    exact refHeader (gone := []) site owns s fits more env grant shift moved (by simp) .refl regs
      u26 u18 u25
  · obtain ⟨pos, live, _⟩ := s.block.live.resolve_left fun no => some no.2
    have full : readLE m2 (h + 16#64) 8 = d + BitVec.ofNat 64 (16 * cap) := by
      have copy := grown.copy (taken_part (s.since.owned owns.object) (b := h + 16#64) (k := 8)
        (by region)) (by simpa using by region)
      have stop : readLE heap (h + 16#64) 8 = d + BitVec.ofNat 64 (16 * cap) := s.stop
      rv_fact
    have pos : 0 < 16 * cap := pos
    have live2 := grown.blocks d (16 * cap) pos some live (by simp)
    rv_run code'
    rw [add_sub_cancel_word]
    rv_heap (leads_delete (n := 16 * cap) heaps (small := by
      have : d.toNat + 16 * cap < 2 ^ 63 := s.block.low
      omega)) with q m3 same keeps ⟨r1, r2, r3, r4⟩
    exact refHeader (gone := [(d, 16 * cap)]) site owns s fits more env grant shift
      moved (by simpa using pos) ((Since.release ⟨r1, r2, r3, r4⟩).parts (by simpa using by region))
      ⟨by rv_fact,
        by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_keeps⟩ (by rv_fact) (by rv_fact) (by rv_fact)

end BtcLean.Impl.ISA.RV64.Parse
