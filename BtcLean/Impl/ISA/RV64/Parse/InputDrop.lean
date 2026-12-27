import BtcLean.Impl.ISA.RV64.Parse.InputBatch
import BtcLean.Impl.ISA.RV64.Parse.InputShift
import BtcLean.Impl.ISA.RV64.Parse.RowsGrow

/-!
  # The end of a request for a larger block in Core's input reader on RV64

  Checked claims:
  * `inputDrop`: the function returns the old block, if there was one, and sets
    the header for the new block.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h d e : Word}
  {size n k c cap goal : Nat} {bs rest : List UInt8} {xs : List TxIn}
  {m heap m1 m2 : Memory} {r u : Nat → Word}

/-- The vector has a block for the whole batch. The code jumps back to the test
that starts the batch. -/
def InputGrown (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal : Nat) (bs : List UInt8)
    (c : Nat) (xs : List TxIn) (k : Nat) (rest : List UInt8) (t : State) : Prop :=
  ∃ e, InputsAt p lib H cell kind v r m a b h size n bs e goal (c + units (104 * goal)) xs k rest
      t.mem ∧ t.pc = coreRV64ReadInputsBase + 210#64 ∧
    InputRegs r h goal (put t.regs 20 18446744073709551611#64) ∧
    t.regs 16 = BitVec.ofNat 64 (104 * xs.length) ∧
    t.regs 27 = e + BitVec.ofNat 64 (104 * xs.length)

set_option maxRecDepth 65536 in
/-- The stores to the header. The old block is `gone` if there was one. -/
theorem inputHeader {m3 : Memory} {gone : List (Word × Nat)}
    (site : ReaderSite p r a b h size 4624 24) (owns : ReaderOwns H r a b h size 4624 24 m)
    (s : RowsLoop p lib H cell kind v inputLayout r m a b h size 4504 4624 41 n bs d cap c xs k rest
      heap)
    (fits : xs.length ≤ cap) (more : cap < goal) (env : ParseHost p lib H cell kind v m3)
    (grant : H.Grant [(r 2 - 4624#64, 4504)] heap m1 (104 * goal) e)
    (shift : Changes [(e, 104 * goal), (d, 104 * cap)] m1 m2)
    (moved : ∀ i < xs.length, Moved inputLayout.live 104 m1 m2 (e + BitVec.ofNat 64 (104 * i))
      (d + BitVec.ofNat 64 (104 * i)))
    (old : ∀ q ∈ gone, q = (d, 104 * cap) ∧ 0 < 104 * cap)
    (freed : Since H gone [(r 2 - 4624#64, 4504)] 0 m2 m3)
    (count : readLE m3 (r 2 - 152#64) 8 = BitVec.ofNat 64 n)
    (regs : InputRegs r h goal (put u 20 18446744073709551611#64))
    (u16 : u 16 = BitVec.ofNat 64 (104 * xs.length)) (u18 : u 18 = BitVec.ofNat 64 (104 * goal))
    (u26 : u 26 = e) :
    Leads p lib ⟨coreRV64ReadInputsBase + 1480#64, u, m3⟩
      (InputGrown p lib H cell kind v r m a b h size n goal bs c xs k rest) := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u8, u9, u19, u21, u23, kept⟩ := regs.held
  have code' := code .readInputs
  rv_run code' 210
  refine leads_pause (known := fun out => Changes [(h, 24)] m3 out ∧ readLE out h 8 = e ∧
    readLE out (h + 8#64) 8 = e + BitVec.ofNat 64 (104 * xs.length) ∧
    readLE out (h + 16#64) 8 = e + BitVec.ofNat 64 (104 * goal) ∧
    readLE out (r 2 - 152#64) 8 = BitVec.ofNat 64 n ∧ ParseHost p lib H cell kind v out)
    ⟨by region, by rv_fact, by rv_fact, by rv_fact; exact BitVec.add_comm _ _, by rv_fact, env⟩
    fun out ⟨stored, first, last, stop, count, env⟩ => ?_
  have grown := RowsLoop.grow (s := s) site owns rfl (by decide) fits more.le
    (show 0 < 104 * goal by omega) env grant shift moved old freed stored first last stop
  exact .done ⟨e, ⟨grown, count⟩, rfl, ⟨by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by
      dsimp only
      rv_keeps⟩, by rv_fact, by rv_fact⟩

set_option maxRecDepth 65536 in
/-- The call that returns the old block. -/
private theorem inputFree {m3 : Memory} (site : ReaderSite p r a b h size 4624 24)
    (owns : ReaderOwns H r a b h size 4624 24 m)
    (s : RowsLoop p lib H cell kind v inputLayout r m a b h size 4504 4624 41 n bs d cap c xs k rest
      heap)
    (fits : xs.length ≤ cap) (more : cap < goal) (env : ParseHost p lib H cell kind v m3)
    (grant : H.Grant [(r 2 - 4624#64, 4504)] heap m1 (104 * goal) e)
    (shift : Changes [(e, 104 * goal), (d, 104 * cap)] m1 m2)
    (moved : ∀ i < xs.length, Moved inputLayout.live 104 m1 m2 (e + BitVec.ofNat 64 (104 * i))
      (d + BitVec.ofNat 64 (104 * i)))
    (step : Since H [] [(r 2 - 168#64, 8)] 0 m2 m3) (stack3 : H.Owned m3 (r 2 - 4624#64) 4624)
    (pos : 0 < 104 * cap) (live : H.block m3 d (104 * cap))
    (length : readLE m3 (r 2 - 168#64) 8 = BitVec.ofNat 64 (104 * xs.length))
    (count : readLE m3 (r 2 - 152#64) 8 = BitVec.ofNat 64 n)
    (regs : InputRegs r h goal (put u 20 18446744073709551611#64))
    (u18 : u 18 = BitVec.ofNat 64 (104 * goal)) (u26 : u 26 = e) (u1 : u 1 = 1160002#64)
    (u10 : u 10 = d) (u11 : u 11 = BitVec.ofNat 64 (104 * cap)) :
    Leads p lib ⟨8745470#64, u, m3⟩
      (InputGrown p lib H cell kind v r m a b h size n goal bs c xs k rest) := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u8, u9, u19, u21, u23, kept⟩ := regs.held
  rv_heap (leads_delete (n := 104 * cap) heaps (small := by
    have : d.toNat + 104 * cap < 2 ^ 63 := s.block.low
    omega) (block := by rw [u10]; exact live)) with q m4 same keeps ⟨r1, r2, r3, r4⟩
  have freed := Since.release ⟨r1, r2, r3, r4⟩
  rw [u10, u2] at freed keeps
  have offOld : Apart (d, 104 * cap) (r 2 - 4624#64, 4624) := s.block.apart owns.stack
  have locals := keeps_copy keeps (taken_part stack3 (b := r 2 - 168#64) (k := 24) (by region))
    (by simpa using ⟨by region, by region⟩)
  have length : readLE m4 (r 2 - 168#64) 8 = BitVec.ofNat 64 (104 * xs.length) := by rv_fact
  have count : readLE m4 (r 2 - 152#64) 8 = BitVec.ofNat 64 n := by rv_fact
  have code' := code .readInputs
  rv_run code' 1480
  exact inputHeader (gone := [(d, 104 * cap)]) site owns s fits more env grant shift
    moved (by simpa using pos) (((step.parts (T := [(r 2 - 4624#64, 4504)])
      (by simpa using by region))).before freed (by simpa using by region)) count
    ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by
      rv_keeps⟩ (by rv_fact) (by rv_fact) (by rv_fact)

set_option maxRecDepth 65536 in
/-- The return of the old block and the stores to the header. -/
theorem inputDrop (site : ReaderSite p r a b h size 4624 24)
    (owns : ReaderOwns H r a b h size 4624 24 m)
    (s : RowsLoop p lib H cell kind v inputLayout r m a b h size 4504 4624 41 n bs d cap c xs k rest
      heap)
    (fits : xs.length ≤ cap) (more : cap < goal) (env : ParseHost p lib H cell kind v m2)
    (grant : H.Grant [(r 2 - 4624#64, 4504)] heap m1 (104 * goal) e)
    (shift : Changes [(e, 104 * goal), (d, 104 * cap)] m1 m2)
    (moved : ∀ i < xs.length, Moved inputLayout.live 104 m1 m2 (e + BitVec.ofNat 64 (104 * i))
      (d + BitVec.ofNat 64 (104 * i)))
    (count : readLE m2 (r 2 - 152#64) 8 = BitVec.ofNat 64 n)
    (first : readLE m2 h 8 = d) (stop : readLE m2 (h + 16#64) 8 = d + BitVec.ofNat 64 (104 * cap))
    (regs : InputRegs r h goal (put u 20 18446744073709551611#64))
    (u16 : u 16 = BitVec.ofNat 64 (104 * xs.length)) (u18 : u 18 = BitVec.ofNat 64 (104 * goal))
    (u26 : u 26 = e) :
    Leads p lib ⟨coreRV64ReadInputsBase + 1452#64, u, m2⟩
      (InputGrown p lib H cell kind v r m a b h size n goal bs c xs k rest) := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u8, u9, u19, u21, u23, kept⟩ := regs.held
  have code' := code .readInputs
  have asked := Since.grant grant
  have shifted := Since.changes (H := H) shift
    (by simpa using ⟨grant.owned, asked.owned s.block.taken⟩)
  have grown : Since H [] [(r 2 - 4624#64, 4504), (d, 104 * cap)] _ heap m2 :=
    (asked.parts (by simp [Part.refl])).trans shifted (by simp)
      (by simpa using ⟨.inr (unused_grant grant), .inl (.inr .refl)⟩)
  rv_run code'
  refine leads_branch (fun none => ?_) fun some => ?_
  · have zero : 104 * cap = 0 := s.block.live.elim (·.1) fun live => absurd none live.2.2
    refine inputHeader (gone := []) site owns s fits more env grant shift moved (by simp) .refl
      count
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by
        rv_keeps⟩ (by rv_fact) (by rv_fact) (by rv_fact)
  · obtain ⟨pos, live, _⟩ := s.block.live.resolve_left fun no => some no.2
    have pos : 0 < 104 * cap := pos
    have live2 := grown.blocks d (104 * cap) pos some live (by simp)
    rv_run code'
    rw [add_sub_cancel_word]
    refine leads_pause (known := fun out => Changes [(r 2 - 168#64, 8)] m2 out ∧
      readLE out (r 2 - 168#64) 8 = BitVec.ofNat 64 (104 * xs.length) ∧
      readLE out (r 2 - 152#64) 8 = BitVec.ofNat 64 n ∧ ParseHost p lib H cell kind v out)
      ⟨by region, by rv_fact, by rv_fact, env⟩ fun m3 ⟨stores, length, count, env⟩ => ?_
    have mine : H.Owned m2 (r 2 - 4624#64) 4624 := grown.owned (s.since.owned owns.stack)
    have step := Since.changes (H := H) stores (by simpa using taken_part mine (by region))
    have live3 := step.blocks d (104 * cap) pos some live2 (by simp)
    exact inputFree site owns s fits more env grant shift moved step (step.owned mine) pos live3
      length
      count ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by
        rv_keeps⟩ (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)

end BtcLean.Impl.ISA.RV64.Parse
