import BtcLean.Impl.ISA.RV64.Parse.OutputBatch
import BtcLean.Impl.ISA.RV64.Parse.OutputShift
import BtcLean.Impl.ISA.RV64.Parse.RowsGrow

/-!
  # The end of a request for a larger block in Core's output reader on RV64

  Checked claims:
  * `outputDrop`: the function returns the old block, if there was one, and sets
    the header for the new block.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h d e : Word}
  {size n k c cap goal : Nat} {bs rest : List UInt8} {xs : List TxOut}
  {m heap m1 m2 : Memory} {r u : Nat → Word}

/-- The vector has a block for the whole batch. The code jumps back to the test
that starts the batch. -/
def OutputGrown (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal : Nat) (bs : List UInt8)
    (c : Nat) (xs : List TxOut) (k : Nat) (rest : List UInt8) (t : State) : Prop :=
  ∃ e, OutputsAt p lib H cell kind v r m a b h size n bs e goal (c + units (40 * goal)) xs k rest
      t.mem ∧ t.pc = coreRV64ReadOutputsBase + 170#64 ∧
    OutputRegs r h n goal (put t.regs 20 18446744073709551607#64) ∧
    t.regs 25 = BitVec.ofNat 64 (40 * xs.length) ∧
    t.regs 27 = e + BitVec.ofNat 64 (40 * xs.length)

set_option maxRecDepth 65536 in
/-- The stores to the header. The old block is `gone` if there was one. -/
theorem outputHeader {m3 : Memory} {gone : List (Word × Nat)}
    (site : ReaderSite p r a b h size 4592 24) (owns : ReaderOwns H r a b h size 4592 24 m)
    (s : OutputsAt p lib H cell kind v r m a b h size n bs d cap c xs k rest heap)
    (fits : xs.length ≤ cap) (more : cap < goal) (env : ParseHost p lib H cell kind v m3)
    (grant : H.Grant [(r 2 - 4592#64, 4472)] heap m1 (40 * goal) e)
    (shift : Changes [(e, 40 * goal)] m1 m2) (moved : Copy m1 m2 e d (40 * xs.length))
    (old : ∀ q ∈ gone, q = (d, 40 * cap) ∧ 0 < 40 * cap)
    (freed : Since H gone [(r 2 - 4592#64, 4472)] 0 m2 m3)
    (regs : OutputRegs r h n goal (put u 20 18446744073709551607#64))
    (u20 : u 20 = BitVec.ofNat 64 (40 * goal)) (u23 : u 23 = e)
    (u25 : u 25 = BitVec.ofNat 64 (40 * xs.length)) :
    Leads p lib ⟨coreRV64ReadOutputsBase + 876#64, u, m3⟩
      (OutputGrown p lib H cell kind v r m a b h size n goal bs c xs k rest) := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u8, u9, u18, u19, u21, u22, u26, kept⟩ := regs.held
  have code' := code .readOutputs
  rv_run code' 876 170
  refine leads_pause (known := fun out => Changes [(h, 24)] m3 out ∧ readLE out h 8 = e ∧
    readLE out (h + 8#64) 8 = e + BitVec.ofNat 64 (40 * xs.length) ∧
    readLE out (h + 16#64) 8 = e + BitVec.ofNat 64 (40 * goal) ∧
    ParseHost p lib H cell kind v out)
    ⟨by region, by rv_fact, by rv_fact, by rv_fact; exact BitVec.add_comm _ _, env⟩
    fun out ⟨stored, first, last, stop, env⟩ => ?_
  have grown := RowsLoop.grow (s := s) site owns rfl (by decide) fits more.le
    (show 0 < 40 * goal by omega) env grant (changes_parts shift (by simpa using .inl .refl))
    (fun i lt => .copy (copy_row lt moved)) old freed
    stored first last stop
  exact .done ⟨e, grown, rfl, ⟨by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by
      dsimp only
      rv_keeps⟩, by rv_fact, by rv_fact⟩

set_option maxRecDepth 65536 in
/-- The return of the old block and the stores to the header. -/
theorem outputDrop (site : ReaderSite p r a b h size 4592 24)
    (owns : ReaderOwns H r a b h size 4592 24 m)
    (s : OutputsAt p lib H cell kind v r m a b h size n bs d cap c xs k rest heap)
    (fits : xs.length ≤ cap) (more : cap < goal) (env : ParseHost p lib H cell kind v m2)
    (grant : H.Grant [(r 2 - 4592#64, 4472)] heap m1 (40 * goal) e)
    (shift : Changes [(e, 40 * goal)] m1 m2) (moved : Copy m1 m2 e d (40 * xs.length))
    (regs : OutputRegs r h n goal (put u 20 18446744073709551607#64)) (u11 : u 11 = d)
    (u20 : u 20 = BitVec.ofNat 64 (40 * goal)) (u23 : u 23 = e)
    (u25 : u 25 = BitVec.ofNat 64 (40 * xs.length)) :
    Leads p lib ⟨coreRV64ReadOutputsBase + 856#64, u, m2⟩
      (OutputGrown p lib H cell kind v r m a b h size n goal bs c xs k rest) := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u8, u9, u18, u19, u21, u22, u26, kept⟩ := regs.held
  have code' := code .readOutputs
  have shifted := Since.changes shift (by simpa using grant.owned)
  have grown :=
    (Since.grant grant).trans shifted (by simp) (by simpa using .inr (unused_grant grant))
  rv_run code'
  refine leads_branch (fun none => ?_) fun some => ?_
  · have zero : 40 * cap = 0 := s.block.live.elim (·.1) fun live => absurd none live.2.2
    exact outputHeader (gone := []) site owns s fits more env grant shift moved (by simp) .refl regs
      u20 u23 u25
  · obtain ⟨pos, live, _⟩ := s.block.live.resolve_left fun no => some no.2
    have full : readLE m2 (h + 16#64) 8 = d + BitVec.ofNat 64 (40 * cap) := by
      have copy := grown.copy (taken_part (s.since.owned owns.object) (b := h + 16#64) (k := 8)
        (by region)) (by simpa using by region)
      have stop : readLE heap (h + 16#64) 8 = d + BitVec.ofNat 64 (40 * cap) := s.stop
      rv_fact
    have pos : 0 < 40 * cap := pos
    have live2 := grown.blocks d (40 * cap) pos some live (by simp)
    rv_run code'
    rw [add_sub_cancel_word]
    rv_heap (leads_delete (n := 40 * cap) heaps
      (small := by have : d.toNat + 40 * cap < 2 ^ 63 := s.block.low; omega)) with
      q m3 same keeps ⟨r1, r2, r3, r4⟩
    exact outputHeader (gone := [(d, 40 * cap)]) site owns s fits more env grant shift
      moved (by simpa using pos) ((Since.release ⟨r1, r2, r3, r4⟩).parts (by simpa using by region))
      ⟨by rv_fact,
        by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by rv_keeps⟩ (by rv_fact) (by rv_fact) (by rv_fact)

end BtcLean.Impl.ISA.RV64.Parse
