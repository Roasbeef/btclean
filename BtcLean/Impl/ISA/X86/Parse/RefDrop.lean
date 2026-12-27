import BtcLean.Impl.ISA.RV64.Parse.RefReserve
import BtcLean.Impl.ISA.X86.Parse.OutputDrop
import BtcLean.Impl.ISA.X86.Parse.RefRegs
import BtcLean.Impl.ISA.X86.Parse.RefsAt

/-!
  # The old block of shared pointers on x86-64

  Behind the move of the pointers the reader returns the old block and writes
  the three addresses of the vector.

  Checked claims:
  * `refDrop`: the vector has a block for the whole batch.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since add_sub_cancel_word changes_parts keeps_copy taken_part
  unused_grant)
open BtcLean.Impl.ISA.RV64.Parse (copy_row refLayout)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h d e : Word}
  {size n k c cap goal : Nat} {bs rest : List UInt8} {xs : List Tx}
  {m heap m1 m2 : Memory} {r u : Nat → Word} {g : Flags}

/-- The vector has a block for the whole batch. The code jumps back to the test
of the batch. -/
def RefGrown (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal : Nat) (bs : List UInt8)
    (c : Nat) (xs : List Tx) (k : Nat) (rest : List UInt8) (t : State) : Prop :=
  ∃ e, RefsAt p lib H fs kind v l r m a b h size n bs e goal (c + units (16 * goal)) xs k rest
      t.mem ∧ t.pc = coreAMD64ReadTxsBase + 279#64 ∧ t.fsBase = fs ∧ RefRegs r h n goal t.regs ∧
    t.regs 8 = BitVec.ofNat 64 (16 * xs.length) ∧
    t.regs 3 = e + BitVec.ofNat 64 (16 * xs.length) ∧ t.regs 1 = e

set_option maxRecDepth 65536 in
/-- The stores to the header. The old block is `gone` if there was one. -/
theorem refHeader {m3 : Memory} {gone : List (Word × Nat)}
    (site : ReaderSite p r l a b h size 5016 5024 24)
    (owns : ReaderOwns H r a b h size 5016 5024 24 m)
    (s : RefsAt p lib H fs kind v l r m a b h size n bs d cap c xs k rest heap)
    (fits : xs.length ≤ cap) (more : cap < goal) (env : ParseHost p lib H fs kind v m3)
    (grant : H.Grant [(r 4 - 5016#64, 4952)] heap m1 (16 * goal) e)
    (shift : Changes [(e, 16 * goal)] m1 m2) (moved : Copy m1 m2 e d (16 * xs.length))
    (old : ∀ q ∈ gone, q = (d, 16 * cap) ∧ 0 < 16 * cap)
    (freed : Since H gone [(r 4 - 5016#64, 4952)] 0 m2 m3) (regs : RefRegs r h n goal u)
    (u15 : u 15 = BitVec.ofNat 64 (16 * goal)) (u1 : u 1 = e)
    (u8 : u 8 = BitVec.ofNat 64 (16 * xs.length)) :
    Leads p lib ⟨coreAMD64ReadTxsBase + 728#64, u, g, m3, fs⟩
      (RefGrown p lib H fs kind v l r m a b h size n goal bs c xs k rest) := by
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u4, u12, u14, u5, u13, df⟩ := regs
  have code' := code .readTxs
  x_run code' 279
  refine leads_pause (known := fun out => Changes [(h, 24)] m3 out ∧ readLE out h 8 = e ∧
    readLE out (h + 8#64) 8 = e + BitVec.ofNat 64 (16 * xs.length) ∧
    readLE out (h + 16#64) 8 = e + BitVec.ofNat 64 (16 * goal) ∧
    ParseHost p lib H fs kind v out)
    ⟨by region, by x_fact, by x_fact, by x_fact, env⟩
    fun out ⟨stored, first, last, stop, env⟩ => ?_
  have grown := RowsLoop.grow (s := s) site owns rfl rfl (by decide) fits more.le
    (show 0 < 16 * goal by omega) env grant (changes_parts shift (by simpa using .inl .refl))
    (fun i lt => .copy (copy_row lt moved)) old freed
    stored first last stop
  exact .done ⟨e, grown, rfl, rfl, ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact⟩, by x_fact, by x_fact, by x_fact⟩

set_option maxRecDepth 65536 in
/-- The return of the old block and the stores to the header. -/
theorem refDrop (site : ReaderSite p r l a b h size 5016 5024 24)
    (owns : ReaderOwns H r a b h size 5016 5024 24 m)
    (s : RefsAt p lib H fs kind v l r m a b h size n bs d cap c xs k rest heap)
    (fits : xs.length ≤ cap) (more : cap < goal) (env : ParseHost p lib H fs kind v m2)
    (grant : H.Grant [(r 4 - 5016#64, 4952)] heap m1 (16 * goal) e)
    (shift : Changes [(e, 16 * goal)] m1 m2) (moved : Copy m1 m2 e d (16 * xs.length))
    (regs : RefRegs r h n goal u) (u9 : u 9 = d) (u15 : u 15 = BitVec.ofNat 64 (16 * goal))
    (u1 : u 1 = e) (u8 : u 8 = BitVec.ofNat 64 (16 * xs.length)) (some : 0 < 16 * cap) :
    Leads p lib ⟨coreAMD64ReadTxsBase + 695#64, u, g, m2, fs⟩
      (RefGrown p lib H fs kind v l r m a b h size n goal bs c xs k rest) := by
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u4, u12, u14, u5, u13, df⟩ := regs
  have code' := code .readTxs
  have shifted := Since.changes shift (by simpa using grant.owned)
  have grown :=
    (Since.grant grant).trans shifted (by simp) (by simpa using .inr (unused_grant grant))
  obtain ⟨pos, alive, nonzero⟩ :=
    s.block.live.resolve_left fun no => absurd no.1 (by change 16 * cap ≠ 0; omega)
  have full : readLE m2 (h + 16#64) 8 = d + BitVec.ofNat 64 (16 * cap) := by
    have copy := grown.copy (taken_part (s.since.owned owns.object) (b := h + 16#64) (k := 8)
      (by region)) (by simpa using by region)
    have stop : readLE heap (h + 16#64) 8 = d + BitVec.ofNat 64 (16 * cap) := s.stop
    x_fact
  have live2 := grown.blocks d (16 * cap) pos nonzero alive (by simp)
  x_run code'
  rw [add_sub_cancel_word]
  refine leads_pause (known := fun out => Changes [(r 4 - 96#64, 24)] m2 out ∧
    readLE out (r 4 - 80#64) 8 = BitVec.ofNat 64 (16 * xs.length) ∧
    readLE out (r 4 - 88#64) 8 = e ∧ readLE out (r 4 - 96#64) 8 = 2048127#64 ∧
    ParseHost p lib H fs kind v out)
    ⟨by region, by x_fact, by x_fact, by x_fact, env⟩
    fun out ⟨spilled, spill8, spill9, ret, env⟩ => ?_
  have stackNow := grown.owned (s.since.owned owns.stack)
  have spills := Since.changes (H := H) spilled (by
    simpa using taken_part stackNow (by region : Part (r 4 - 96#64, 24) (r 4 - 5016#64, 5024)))
  have live3 := spills.blocks d (16 * cap) pos nonzero live2 (by simp)
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  clear code'
  x_heap (leads_delete (H := H) (n := 16 * cap) heaps
    (link := by
      simp only [↓readPut]
      rw [show r 4 + 18446744073709551520#64 = r 4 - 96#64 by x_fact, ret, Wide.Canonical]
      decide)
    (small := by have : d.toNat + 16 * cap < 2 ^ 63 := s.block.low; omega)
    (block := by simpa only [↓readPut] using live3)) with q m3 same keeps release
  rw [show r 4 + 18446744073709547424#64 = r 4 - 4192#64 by x_fact] at release
  have since := (spills.parts (T := [(r 4 - 5016#64, 4952)]) (by simpa using by region)).before
    ((Since.release release).parts (T := [(r 4 - 5016#64, 4952)]) (by simpa using by region))
    (by simpa using .refl)
  have off := (s.block.apart owns.stack).mono_right
    (by region : Part (r 4 - 96#64, 24) (r 4 - 5016#64, 5024))
  have held : Copy out m3 (r 4 - 96#64) (r 4 - 96#64) 24 :=
    keeps_copy release.keeps (spills.owned (taken_part stackNow
      (by region : Part (r 4 - 96#64, 24) (r 4 - 5016#64, 5024))))
      (by simpa using ⟨off, by region⟩)
  have code' := code .readTxs
  x_run code' 728
  exact refHeader (gone := [(d, 16 * cap)]) site owns s fits more env grant shift
    moved (by simpa using some) since
    ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩ (by x_fact)
    (by x_fact) (by x_fact)

end BtcLean.Impl.ISA.X86.Parse
