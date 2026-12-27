import BtcLean.Impl.ISA.RV64.Parse.ItemLayout
import BtcLean.Impl.ISA.RV64.Chain.SinceAfter
import BtcLean.Impl.ISA.X86.Parse.ItemBatch
import BtcLean.Impl.ISA.X86.Parse.RowsGrow

/-!
  # The end of a larger block for the items of a witness stack in Core on x86-64

  Checked claims:
  * `itemHeader`: the stores to the header of the vector.
  * `itemDrop`: the return of the old block.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part part_slice copy_keep keeps_copy unused_grant
  changes_copy add_sub_cancel_word copy_trans
  changes_parts)
open BtcLean.Impl.ISA.RV64.Parse (Moved Room itemLayout)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h d e : Word}
  {size n k c cap goal : Nat} {bs rest : List UInt8} {xs : List (CountedList UInt8)}
  {m heap m1 m2 : Memory} {r u : Nat → Word} {g : Flags}

/-- The vector has a block for the whole batch. The code goes on with the next
item. -/
def ItemsReady (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal : Nat) (bs : List UInt8)
    (c : Nat) (xs : List (CountedList UInt8)) (k : Nat) (rest : List UInt8) (t : State) : Prop :=
  ∃ e, ItemsAt p lib H fs kind v l r m a b h size n goal bs e goal (c + units (24 * goal)) xs k
      rest t.mem ∧ t.pc = coreAMD64ReadTxBase + 1328#64 ∧ t.fsBase = fs ∧
    t.regs 4 = r 4 - 312#64 ∧ Forward t.regs

set_option maxRecDepth 65536 in
/-- The stores to the header. The old block is `gone` if there was one. -/
theorem itemHeader {m3 : Memory} {gone : List (Word × Nat)}
    (site : ReaderSite p r l a b h size 4824 4832 24)
    (owns : ReaderOwns H r a b h size 4824 4832 24 m)
    (s : RowsLoop p lib H fs kind v l itemLayout r m a b h size 4760 4824 4832 1 n bs d cap c xs
      k rest heap)
    (fits : xs.length ≤ cap) (more : cap < goal) (few : xs.length < goal)
    (words : 24 * goal < 2 ^ 63) (env : ParseHost p lib H fs kind v m3)
    (mine : H.Owned m3 (r 4 - 4824#64) 4832)
    (grant : H.Grant [(r 4 - 4824#64, 4760)] heap m1 (24 * goal) e)
    (shift : Changes [(e, 24 * goal), (d, 24 * cap)] m1 m2)
    (moved : ∀ i < xs.length, Moved itemLayout.live 24 m1 m2 (e + BitVec.ofNat 64 (24 * i))
      (d + BitVec.ofNat 64 (24 * i)))
    (old : ∀ q ∈ gone, q = (d, 24 * cap) ∧ 0 < 24 * cap)
    (freed : Since H gone [(r 4 - 4824#64, 4760)] 0 m2 m3)
    {f : Word} (slots : ItemSlots r h f goal n m3)
    (same : Copy m m3 (r 4 - 256#64) (r 4 - 256#64) 192)
    (u3 : u 3 = e) (u4 : u 4 = r 4 - 312#64) (u5 : u 5 = BitVec.ofNat 64 (24 * xs.length))
    (u12 : u 12 = BitVec.ofNat 64 (24 * goal)) (df : Forward u) :
    Leads p lib ⟨coreAMD64ReadTxBase + 2227#64, u, g, m3, fs⟩
      (ItemsReady p lib H fs kind v l r m a b h size n goal bs c xs k rest) := by
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨pairSlot, itemSlot, inputSlot, goalSlot, countSlot⟩ := slots
  have code' := code .readTx
  x_run code' 2244
  refine leads_pause (known := fun out => Changes [(r 4 - 296#64, 8)] m3 out ∧
    readLE out (r 4 - 296#64) 8 = e + BitVec.ofNat 64 (24 * xs.length) ∧
    ParseHost p lib H fs kind v out) ⟨by region, by x_fact, env⟩
    fun m4 ⟨spill, slot, env⟩ => ?_
  have code' := env.code .readTx
  x_run code'
  refine leads_pause (known := fun out => Changes [(h, 24)] m4 out ∧ readLE out h 8 = e ∧
    readLE out (h + 8#64) 8 = e + BitVec.ofNat 64 (24 * xs.length) ∧
    readLE out (h + 16#64) 8 = e + BitVec.ofNat 64 (24 * goal) ∧
    ParseHost p lib H fs kind v out)
    ⟨by region, by x_fact, by x_fact, by x_fact, env⟩
    fun out ⟨stored, first, last, stop, env⟩ => ?_
  have spilled : Since H [] [(r 4 - 4824#64, 4760)] 0 m3 m4 :=
    (Since.changes (H := H) spill (by simpa using taken_part mine (by region))).parts
      (by simpa using by region)
  have freed' := freed.after spilled (by simpa using .inl .refl)
  have grown := RowsLoop.grow (s := s) site owns rfl rfl (by decide) fits more.le
    (show 0 < 24 * goal by omega) env grant shift moved old
    (freed'.less (Nat.le_refl _)) stored first last stop
  have both : Changes [(r 4 - 296#64, 8), (h, 24)] m3 out :=
    (changes_parts spill (by simp [Part.refl])).trans
      (changes_parts stored (by simp [Part.refl]))
  have offStack : Apart (h, 24) (r 4 - 4824#64, 4832) := (three.symm)
  have front : Copy m3 out (r 4 - 304#64) (r 4 - 304#64) 8 :=
    changes_copy both (by
      simpa using ⟨by region, offStack.mono_right (by region : Part (r 4 - 304#64, 8) _)⟩)
  have back : Copy m3 out (r 4 - 288#64) (r 4 - 288#64) 224 :=
    changes_copy both (by
      simpa using ⟨by region, offStack.mono_right (by region : Part (r 4 - 288#64, 224) _)⟩)
  have slots' : ItemSlots r h (e + BitVec.ofNat 64 (24 * xs.length)) goal n out := by
    have slot' : readLE out (r 4 - 296#64) 8 = e + BitVec.ofNat 64 (24 * xs.length) := by
      have keeps := changes_copy stored (a := r 4 - 296#64) (n := 8)
        (by simpa using offStack.mono_right (by region : Part (r 4 - 296#64, 8) _))
      x_fact
    exact ⟨by x_fact, slot', by x_fact, by x_fact, by x_fact⟩
  have same' : Copy m out (r 4 - 256#64) (r 4 - 256#64) 192 := by
    refine copy_trans (changes_copy both (by
      simpa using ⟨by region, offStack.mono_right (by region : Part (r 4 - 256#64, 192) _)⟩))
      same
  rw [item_count (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine leads_branch (fun no => absurd no (by omega)) fun _ => ?_
  exact .done ⟨e, ⟨grown, slots', same'⟩, rfl, rfl, by x_fact, by x_fact⟩

set_option maxRecDepth 65536 in
/-- The return of the old block and the stores to the header. -/
theorem itemDrop (site : ReaderSite p r l a b h size 4824 4832 24)
    (owns : ReaderOwns H r a b h size 4824 4832 24 m)
    (s : RowsLoop p lib H fs kind v l itemLayout r m a b h size 4760 4824 4832 1 n bs d cap c xs
      k rest heap)
    (fits : xs.length ≤ cap) (more : cap < goal) (few : xs.length < goal)
    (words : 24 * goal < 2 ^ 63) (env : ParseHost p lib H fs kind v m2)
    (grant : H.Grant [(r 4 - 4824#64, 4760)] heap m1 (24 * goal) e)
    (shift : Changes [(e, 24 * goal), (d, 24 * cap)] m1 m2)
    (moved : ∀ i < xs.length, Moved itemLayout.live 24 m1 m2 (e + BitVec.ofNat 64 (24 * i))
      (d + BitVec.ofNat 64 (24 * i)))
    (stop : readLE m2 (h + 16#64) 8 = d + BitVec.ofNat 64 (24 * cap))
    (slots : ItemSlots r h (d + BitVec.ofNat 64 (24 * xs.length)) goal n m2)
    (same : Copy m m2 (r 4 - 256#64) (r 4 - 256#64) 192)
    (u3 : u 3 = e) (u4 : u 4 = r 4 - 312#64) (u5 : u 5 = BitVec.ofNat 64 (24 * xs.length))
    (u7 : u 7 = d) (u12 : u 12 = BitVec.ofNat 64 (24 * goal)) (df : Forward u) :
    Leads p lib ⟨coreAMD64ReadTxBase + 2197#64, u, g, m2, fs⟩
      (ItemsReady p lib H fs kind v l r m a b h size n goal bs c xs k rest) := by
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨pairSlot, itemSlot, inputSlot, goalSlot, countSlot⟩ := slots
  have code' := code .readTx
  have asked := Since.grant grant
  have shifted := Since.changes (H := H) shift
    (by simpa using ⟨grant.owned, asked.owned s.block.taken⟩)
  have grown : Since H [] [(r 4 - 4824#64, 4760), (d, 24 * cap)] _ heap m2 :=
    (asked.parts (by simp [Part.refl])).trans shifted (by simp)
      (by simpa using ⟨.inr (unused_grant grant), .inl (.inr .refl)⟩)
  have mine : H.Owned m2 (r 4 - 4824#64) 4832 := grown.owned (s.since.owned owns.stack)
  x_run code'
  refine leads_branch (fun none => ?_) fun some => ?_
  · have zero : 24 * cap = 0 := s.block.live.elim (·.1) fun live => absurd none live.2.2
    exact itemHeader (gone := []) site owns s fits more few words env mine grant shift moved
      (by simp) .refl ⟨pairSlot, itemSlot, inputSlot, goalSlot, countSlot⟩ same u3 (by x_fact)
      (by x_fact) (by x_fact) (by x_fact)
  · obtain ⟨pos, live, _⟩ := s.block.live.resolve_left fun no => some no.2
    have pos : 0 < 24 * cap := pos
    have live2 := grown.blocks d (24 * cap) pos some live (by simp)
    x_run code'
    refine leads_pause (known := fun out => Changes [(r 4 - 320#64, 8), (r 4 - 296#64, 8)] m2 out ∧
      readLE out (r 4 - 320#64) 8 = 2145123#64 ∧
      readLE out (r 4 - 296#64) 8 = d + BitVec.ofNat 64 (24 * cap) ∧ ParseHost p lib H fs kind v
      out)
      ⟨by region, by x_fact, by x_fact, env⟩ fun m3 ⟨stores, ret, spilled, env⟩ => ?_
    have step := Since.changes (H := H) stores (by
      simpa using ⟨taken_part mine (b := r 4 - 320#64) (k := 8) (by region),
        taken_part mine (b := r 4 - 296#64) (k := 8) (by region)⟩)
    have live3 := step.blocks d (24 * cap) pos some live2 (by simp)
    have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
    have ⟨guard, guardFixed, keep, bytes, _⟩ := host
    clear code'
    x_heap (leads_delete (H := H) (n := 24 * cap) heaps
      (link := by
        simp only [↓readPut]
        rw [show r 4 + 18446744073709551296#64 = r 4 - 320#64 by x_fact, ret, Wide.Canonical]
        decide)
      (size := by
        simp only [↓readPut]
        exact add_sub_cancel_word _ _)
      (small := by have : d.toNat + 24 * cap < 2 ^ 63 := s.block.low; omega)
      (block := by simpa only [↓readPut] using live3)) with q m4 same' keeps release
    rw [show r 4 + 18446744073709547200#64 = r 4 - 4416#64 by x_fact] at release
    have since := (step.parts (T := [(r 4 - 4824#64, 4760)])
      (by simpa using ⟨by region, by region⟩)).before
      ((Since.release release).parts (T := [(r 4 - 4824#64, 4760)]) (by simpa using by region))
      (by simpa using .refl)
    have off := (s.block.apart owns.stack)
    have copied {x : Word} {count : Nat} (part : Part (x, count) (r 4 - 312#64, 248))
        (apart : Apart (r 4 - 320#64, 8) (x, count) ∧ Apart (r 4 - 296#64, 8) (x, count)) :
        Copy m2 m4 x x count := by
      have inside : Part (x, count) (r 4 - 4824#64, 4832) := part.trans (by region)
      refine copy_trans (keeps_copy release.keeps (step.owned (taken_part mine inside))
        (by simpa using ⟨off.mono_right inside,
          (show Apart (r 4 - 4416#64, 4096) (r 4 - 312#64, 248) by region).mono_right part⟩))
        (changes_copy stores (by simpa using apart))
    have mine4 : H.Owned m4 (r 4 - 4824#64) 4832 := fun i lt =>
      release.taken _ (step.owned mine i lt)
        (Nat.not_lt.mp fun hit => off _ hit (hits_offset lt))
    have front := copied (x := r 4 - 304#64) (count := 8) (by region) ⟨by region, by region⟩
    have back := copied (x := r 4 - 288#64) (count := 224) (by region) ⟨by region, by region⟩
    have slot4 : readLE m4 (r 4 - 296#64) 8 = d + BitVec.ofNat 64 (24 * cap) := by
      have saved := keeps_copy release.keeps (step.owned (taken_part mine
        (show Part (r 4 - 296#64, 8) _ by region)))
        (by simpa using ⟨off.mono_right (by region : Part (r 4 - 296#64, 8) _), by region⟩)
      x_fact
    have slots4 : ItemSlots r h (d + BitVec.ofNat 64 (24 * cap)) goal n m4 :=
      ⟨by x_fact, slot4, by x_fact, by x_fact, by x_fact⟩
    have same4 : Copy m m4 (r 4 - 256#64) (r 4 - 256#64) 192 :=
      copy_trans (copied (by region) ⟨by region, by region⟩) same
    exact itemHeader (gone := [(d, 24 * cap)]) site owns s fits more few words env mine4 grant
      shift moved (by simpa using pos) since slots4 same4 (by x_fact) (by x_fact) (by x_fact)
      (by x_fact) (by x_fact)

end BtcLean.Impl.ISA.X86.Parse
