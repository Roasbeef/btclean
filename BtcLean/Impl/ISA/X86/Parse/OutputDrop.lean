import BtcLean.Impl.ISA.RV64.Parse.OutputDrop
import BtcLean.Impl.ISA.X86.Parse.OutputBatch
import BtcLean.Impl.ISA.X86.Parse.RowsGrow

/-!
  # The old block of the outputs in Core on x86-64

  After the records have moved, the code returns the old block, if there was
  one, and stores the new addresses in the header.

  Checked claims:
  * `outputDrop`: the facts of the loop hold for the new block.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since add_sub_cancel_word changes_parts keeps_copy taken_part
  unused_grant)
open BtcLean.Impl.ISA.RV64.Parse (copy_row)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h d e : Word}
  {size n k c cap goal : Nat} {bs rest : List UInt8} {xs : List TxOut}
  {m heap m1 m2 : Memory} {r u : Nat → Word} {g : Flags}

/-- The vector has a block for the whole batch. The code jumps back to the test
that starts the batch. -/
def OutputGrown (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal : Nat) (bs : List UInt8)
    (c : Nat) (xs : List TxOut) (k : Nat) (rest : List UInt8) (t : State) : Prop :=
  ∃ e, OutputsAt p lib H fs kind v l r m a b h size n bs e goal (c + units (40 * goal)) xs k rest
      t.mem ∧ t.pc = coreAMD64ReadOutputsBase + 181#64 ∧ t.fsBase = fs ∧
    OutputRegs r h n goal t.regs ∧ t.regs 8 = BitVec.ofNat 64 (40 * xs.length) ∧
    t.regs 6 = e + BitVec.ofNat 64 (40 * xs.length)

set_option maxRecDepth 65536 in
/-- The stores to the header. The old block is `gone` if there was one. -/
theorem outputHeader {m3 : Memory} {gone : List (Word × Nat)}
    (site : ReaderSite p r l a b h size 4472 4480 24)
    (owns : ReaderOwns H r a b h size 4472 4480 24 m)
    (s : OutputsAt p lib H fs kind v l r m a b h size n bs d cap c xs k rest heap)
    (fits : xs.length ≤ cap) (more : cap < goal) (env : ParseHost p lib H fs kind v m3)
    (grant : H.Grant [(r 4 - 4472#64, 4408)] heap m1 (40 * goal) e)
    (shift : Changes [(e, 40 * goal)] m1 m2) (moved : Copy m1 m2 e d (40 * xs.length))
    (old : ∀ q ∈ gone, q = (d, 40 * cap) ∧ 0 < 40 * cap)
    (freed : Since H gone [(r 4 - 4472#64, 4408)] 0 m2 m3) (regs : OutputRegs r h n goal u)
    (u15 : u 15 = BitVec.ofNat 64 (40 * goal)) (u9 : u 9 = e)
    (u8 : u 8 = BitVec.ofNat 64 (40 * xs.length)) :
    Leads p lib ⟨coreAMD64ReadOutputsBase + 679#64, u, g, m3, fs⟩
      (OutputGrown p lib H fs kind v l r m a b h size n goal bs c xs k rest) := by
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u4, u5, u3, u12, u13, u14, df⟩ := regs
  have code' := code .readOutputs
  x_run code' 181
  refine leads_pause (known := fun out => Changes [(h, 24)] m3 out ∧ readLE out h 8 = e ∧
    readLE out (h + 8#64) 8 = e + BitVec.ofNat 64 (40 * xs.length) ∧
    readLE out (h + 16#64) 8 = e + BitVec.ofNat 64 (40 * goal) ∧
    ParseHost p lib H fs kind v out)
    ⟨by region, by x_fact, by x_fact, by x_fact, env⟩
    fun out ⟨stored, first, last, stop, env⟩ => ?_
  have grown := RowsLoop.grow (s := s) site owns rfl rfl (by decide) fits more.le
    (show 0 < 40 * goal by omega) env grant (changes_parts shift (by simpa using .inl .refl))
    (fun i lt => .copy (copy_row lt moved)) old freed
    stored first last stop
  exact .done ⟨e, grown, rfl, rfl, ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact, by x_fact⟩, by x_fact, by x_fact⟩

set_option maxRecDepth 65536 in
/-- The return of the old block and the stores to the header. -/
theorem outputDrop (site : ReaderSite p r l a b h size 4472 4480 24)
    (owns : ReaderOwns H r a b h size 4472 4480 24 m)
    (s : OutputsAt p lib H fs kind v l r m a b h size n bs d cap c xs k rest heap)
    (fits : xs.length ≤ cap) (more : cap < goal) (env : ParseHost p lib H fs kind v m2)
    (grant : H.Grant [(r 4 - 4472#64, 4408)] heap m1 (40 * goal) e)
    (shift : Changes [(e, 40 * goal)] m1 m2) (moved : Copy m1 m2 e d (40 * xs.length))
    (regs : OutputRegs r h n goal u) (u7 : u 7 = d) (u15 : u 15 = BitVec.ofNat 64 (40 * goal))
    (u9 : u 9 = e) (u8 : u 8 = BitVec.ofNat 64 (40 * xs.length)) :
    Leads p lib ⟨coreAMD64ReadOutputsBase + 644#64, u, g, m2, fs⟩
      (OutputGrown p lib H fs kind v l r m a b h size n goal bs c xs k rest) := by
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u4, u5, u3, u12, u13, u14, df⟩ := regs
  have code' := code .readOutputs
  have shifted := Since.changes shift (by simpa using grant.owned)
  have grown :=
    (Since.grant grant).trans shifted (by simp) (by simpa using .inr (unused_grant grant))
  x_run code'
  refine leads_branch (fun none => ?_) fun some => ?_
  · have zero : 40 * cap = 0 := s.block.live.elim (·.1) fun live => absurd none live.2.2
    exact outputHeader (gone := []) site owns s fits more env grant shift moved (by simp) .refl regs
      u15 u9 u8
  · obtain ⟨pos, live, _⟩ := s.block.live.resolve_left fun no => some no.2
    have full : readLE m2 (h + 16#64) 8 = d + BitVec.ofNat 64 (40 * cap) := by
      have copy := grown.copy (taken_part (s.since.owned owns.object) (b := h + 16#64) (k := 8)
        (by region)) (by simpa using by region)
      have stop : readLE heap (h + 16#64) 8 = d + BitVec.ofNat 64 (40 * cap) := s.stop
      x_fact
    have pos : 0 < 40 * cap := pos
    have live2 := grown.blocks d (40 * cap) pos some live (by simp)
    x_run code'
    rw [add_sub_cancel_word]
    refine leads_pause (known := fun out => Changes [(r 4 - 112#64, 24)] m2 out ∧
      readLE out (r 4 - 96#64) 8 = BitVec.ofNat 64 (40 * xs.length) ∧
      readLE out (r 4 - 104#64) 8 = e ∧ readLE out (r 4 - 112#64) 8 = 2142798#64 ∧
      ParseHost p lib H fs kind v out)
      ⟨by region, by x_fact, by x_fact, by x_fact, env⟩
      fun out ⟨spilled, spill8, spill9, ret, env⟩ => ?_
    have stackNow := grown.owned (s.since.owned owns.stack)
    have spills := Since.changes (H := H) spilled (by
      simpa using taken_part stackNow (by region : Part (r 4 - 112#64, 24) (r 4 - 4472#64, 4480)))
    have live3 := spills.blocks d (40 * cap) pos some live2 (by simp)
    have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
    have ⟨guard, guardFixed, keep, bytes, _⟩ := host
    clear code'
    x_heap (leads_delete (H := H) (n := 40 * cap) heaps
      (link := by
        simp only [↓readPut]
        rw [show r 4 + 18446744073709551504#64 = r 4 - 112#64 by x_fact, ret, Wide.Canonical]
        decide)
      (small := by have : d.toNat + 40 * cap < 2 ^ 63 := s.block.low; omega)
      (block := by simpa only [↓readPut] using live3)) with q m3 same keeps release
    rw [show r 4 + 18446744073709547408#64 = r 4 - 4208#64 by x_fact] at release
    have since := (spills.parts (T := [(r 4 - 4472#64, 4408)]) (by simpa using by region)).before
      ((Since.release release).parts (T := [(r 4 - 4472#64, 4408)]) (by simpa using by region))
      (by simpa using .refl)
    have off := (s.block.apart owns.stack).mono_right
      (by region : Part (r 4 - 112#64, 24) (r 4 - 4472#64, 4480))
    have held : Copy out m3 (r 4 - 112#64) (r 4 - 112#64) 24 :=
      keeps_copy release.keeps (spills.owned (taken_part stackNow
        (by region : Part (r 4 - 112#64, 24) (r 4 - 4472#64, 4480))))
        (by simpa using ⟨off, by region⟩)
    have code' := code .readOutputs
    x_run code' 679
    exact outputHeader (gone := [(d, 40 * cap)]) site owns s fits more env grant shift
      moved (by simpa using pos) since
      ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩ (by x_fact)
      (by x_fact) (by x_fact)

end BtcLean.Impl.ISA.X86.Parse
