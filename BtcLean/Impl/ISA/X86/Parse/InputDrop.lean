import BtcLean.Impl.ISA.X86.Parse.InputBatch
import BtcLean.Impl.ISA.X86.Parse.InputShift
import BtcLean.Impl.ISA.X86.Parse.RowsGrow

/-!
  # The old block of the inputs in Core on x86-64

  After the records have moved, the code returns the old block, if there was
  one, and stores the new addresses in the header.

  Checked claims:
  * `inputDrop`: the facts of the loop hold for the new block.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since add_sub_cancel_word keeps_copy taken_part unused_grant)
open BtcLean.Impl.ISA.RV64.Parse (Moved inputLayout)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h d e : Word}
  {size n k c cap goal : Nat} {bs rest : List UInt8} {xs : List TxIn}
  {m heap m1 m2 : Memory} {r u : Nat → Word} {g : Flags}

/-- The vector has a block for the whole batch. The code goes on in the test that
starts the batch. -/
def InputGrown (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal : Nat) (bs : List UInt8)
    (c : Nat) (xs : List TxIn) (k : Nat) (rest : List UInt8) (t : State) : Prop :=
  ∃ e, InputsAt p lib H fs kind v l r m a b h size n bs e goal (c + units (104 * goal)) xs k rest
      t.mem ∧ t.pc = coreAMD64ReadInputsBase + 254#64 ∧ t.fsBase = fs ∧
    InputRegs r h n goal t.regs ∧ t.regs 14 = BitVec.ofNat 64 (104 * xs.length) ∧
    t.regs 6 = e + BitVec.ofNat 64 (104 * xs.length)

set_option maxRecDepth 65536 in
/-- The stores to the header. The old block is `gone` if there was one. -/
theorem inputHeader {m3 : Memory} {gone : List (Word × Nat)}
    (site : ReaderSite p r l a b h size 4504 4512 24)
    (owns : ReaderOwns H r a b h size 4504 4512 24 m)
    (s : InputsAt p lib H fs kind v l r m a b h size n bs d cap c xs k rest heap)
    (fits : xs.length ≤ cap) (more : cap < goal) (env : ParseHost p lib H fs kind v m3)
    (grant : H.Grant [(r 4 - 4504#64, 4440)] heap m1 (104 * goal) e)
    (shift : Changes [(e, 104 * goal), (d, 104 * cap)] m1 m2)
    (moved : ∀ i < xs.length, Moved inputLayout.live 104 m1 m2 (e + BitVec.ofNat 64 (104 * i))
      (d + BitVec.ofNat 64 (104 * i)))
    (old : ∀ q ∈ gone, q = (d, 104 * cap) ∧ 0 < 104 * cap)
    (freed : Since H gone [(r 4 - 4504#64, 4440)] 0 m2 m3)
    (newPtr : readLE m3 (r 4 - 104#64) 8 = e)
    (bytes : readLE m3 (r 4 - 96#64) 8 = BitVec.ofNat 64 (104 * goal))
    (regs : InputRegs r h n goal u) (u14 : u 14 = BitVec.ofNat 64 (104 * xs.length)) :
    Leads p lib ⟨coreAMD64ReadInputsBase + 1203#64, u, g, m3, fs⟩
      (InputGrown p lib H fs kind v l r m a b h size n goal bs c xs k rest) := by
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes', _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u4, u13, u3, u5, u12, u15, df⟩ := regs
  have code' := code .readInputs
  x_run code' 254
  refine leads_pause (known := fun out => Changes [(h, 24)] m3 out ∧ readLE out h 8 = e ∧
    readLE out (h + 8#64) 8 = e + BitVec.ofNat 64 (104 * xs.length) ∧
    readLE out (h + 16#64) 8 = e + BitVec.ofNat 64 (104 * goal) ∧
    ParseHost p lib H fs kind v out)
    ⟨by region, by x_fact, by x_fact, by x_fact, env⟩
    fun out ⟨stored, first, last, stop, env⟩ => ?_
  have grown := RowsLoop.grow (s := s) site owns rfl rfl (by decide) fits more.le
    (show 0 < 104 * goal by omega) env grant shift moved old freed stored first last stop
  exact .done ⟨e, grown, rfl, rfl, ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact, by x_fact⟩, by x_fact, by x_fact⟩

set_option maxRecDepth 65536 in
/-- The return of the old block and the stores to the header. -/
theorem inputDrop (site : ReaderSite p r l a b h size 4504 4512 24)
    (owns : ReaderOwns H r a b h size 4504 4512 24 m)
    (s : InputsAt p lib H fs kind v l r m a b h size n bs d cap c xs k rest heap)
    (fits : xs.length ≤ cap) (more : cap < goal) (env : ParseHost p lib H fs kind v m2)
    (grant : H.Grant [(r 4 - 4504#64, 4440)] heap m1 (104 * goal) e)
    (shift : Changes [(e, 104 * goal), (d, 104 * cap)] m1 m2)
    (moved : ∀ i < xs.length, Moved inputLayout.live 104 m1 m2 (e + BitVec.ofNat 64 (104 * i))
      (d + BitVec.ofNat 64 (104 * i)))
    (first : readLE m2 h 8 = d) (stop : readLE m2 (h + 16#64) 8 = d + BitVec.ofNat 64 (104 * cap))
    (newPtr : readLE m2 (r 4 - 104#64) 8 = e)
    (bytes : readLE m2 (r 4 - 96#64) 8 = BitVec.ofNat 64 (104 * goal))
    (regs : InputRegs r h n goal u) (u14 : u 14 = BitVec.ofNat 64 (104 * xs.length)) :
    Leads p lib ⟨coreAMD64ReadInputsBase + 1179#64, u, g, m2, fs⟩
      (InputGrown p lib H fs kind v l r m a b h size n goal bs c xs k rest) := by
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes', _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u4, u13, u3, u5, u12, u15, df⟩ := regs
  have code' := code .readInputs
  have asked := Since.grant grant
  have shifted := Since.changes (H := H) shift
    (by simpa using ⟨grant.owned, asked.owned s.block.taken⟩)
  have grown : Since H [] [(r 4 - 4504#64, 4440), (d, 104 * cap)] _ heap m2 :=
    (asked.parts (by simp [Part.refl])).trans shifted (by simp)
      (by simpa using ⟨.inr (unused_grant grant), .inl (.inr .refl)⟩)
  x_run code'
  refine leads_branch (fun none => ?_) fun some => ?_
  · have zero : 104 * cap = 0 := s.block.live.elim (·.1) fun live => absurd none live.2.2
    exact inputHeader (gone := []) site owns s fits more env grant shift moved (by simp) .refl
      newPtr bytes ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
      (by x_fact)
  · obtain ⟨pos, live, _⟩ := s.block.live.resolve_left fun no => some no.2
    have pos : 0 < 104 * cap := pos
    have live2 := grown.blocks d (104 * cap) pos some live (by simp)
    have full : readLE m2 (h + 16#64) 8 = d + BitVec.ofNat 64 (104 * cap) := stop
    x_run code'
    rw [add_sub_cancel_word]
    refine leads_pause (known := fun out => Changes [(r 4 - 144#64, 8)] m2 out ∧
      readLE out (r 4 - 144#64) 8 = 2142003#64 ∧ ParseHost p lib H fs kind v out)
      ⟨by region, by x_fact, env⟩ fun m3 ⟨stores, ret, env⟩ => ?_
    have mine : H.Owned m2 (r 4 - 4504#64) 4512 := grown.owned (s.since.owned owns.stack)
    have step := Since.changes (H := H) stores (by
      simpa using taken_part mine (b := r 4 - 144#64) (k := 8) (by region))
    have live3 := step.blocks d (104 * cap) pos some live2 (by simp)
    have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
    have ⟨guard, guardFixed, keep, bytes', _⟩ := host
    clear code'
    x_heap (leads_delete (H := H) (n := 104 * cap) heaps
      (link := by
        simp only [↓readPut]
        rw [show r 4 + 18446744073709551472#64 = r 4 - 144#64 by x_fact, ret, Wide.Canonical]
        decide)
      (small := by have : d.toNat + 104 * cap < 2 ^ 63 := s.block.low; omega)
      (block := by simpa only [↓readPut] using live3)) with q m4 same keeps release
    rw [show r 4 + 18446744073709547376#64 = r 4 - 4240#64 by x_fact] at release
    have since := (step.parts (T := [(r 4 - 4504#64, 4440)]) (by simpa using by region)).before
      ((Since.release release).parts (T := [(r 4 - 4504#64, 4440)]) (by simpa using by region))
      (by simpa using .refl)
    have off := (s.block.apart owns.stack).mono_right
      (by region : Part (r 4 - 112#64, 24) (r 4 - 4504#64, 4512))
    have held : Copy m3 m4 (r 4 - 112#64) (r 4 - 112#64) 24 :=
      keeps_copy release.keeps (step.owned (taken_part mine
        (by region : Part (r 4 - 112#64, 24) (r 4 - 4504#64, 4512))))
        (by simpa using ⟨off, by region⟩)
    have newPtr' : readLE m4 (r 4 - 104#64) 8 = e := by x_fact
    have bytes'' : readLE m4 (r 4 - 96#64) 8 = BitVec.ofNat 64 (104 * goal) := by x_fact
    exact inputHeader (gone := [(d, 104 * cap)]) site owns s fits more env grant shift moved
      (by simpa using pos) since newPtr' bytes''
      ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩ (by x_fact)

end BtcLean.Impl.ISA.X86.Parse
