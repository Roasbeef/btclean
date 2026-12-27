import BtcLean.Impl.ISA.X86.Parse.HashHost
import BtcLean.Impl.ISA.X86.Parse.ItemDrop
import BtcLean.Impl.ISA.X86.Parse.ItemShift

/-!
  # A larger block for the items of a witness stack in Core on x86-64

  Checked claims:
  * `itemReserve`: before the first item of a batch the vector gets a block for
    the whole batch and keeps its items.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part part_slice copy_keep keeps_copy unused_grant
  changes_copy add_sub_cancel_word copy_trans offsets_ne changes_parts)
open BtcLean.Impl.ISA.RV64.Parse (Moved Room itemLayout RowBlock)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h d : Word}
  {size n k c goal : Nat} {bs rest : List UInt8} {xs : List (CountedList UInt8)}
  {m heap : Memory} {r u : Nat → Word} {g : Flags}

/-- The size of the block. -/
theorem item_size (g : Nat) : (BitVec.ofNat 64 g + BitVec.ofNat 64 g <<< 1) <<< 3 =
    BitVec.ofNat 64 (24 * g) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

set_option maxRecDepth 65536 in
/-- The code before the first item of a batch. The block is full. -/
theorem itemReserve (site : ReaderSite p r l a b h size 4824 4832 24)
    (owns : ReaderOwns H r a b h size 4824 4832 24 m)
    (s : RowsLoop p lib H fs kind v l itemLayout r m a b h size 4760 4824 4832 1 n bs d
      xs.length c xs k rest heap)
    {f : Word} (slots : ItemSlots r h f goal n heap)
    (same : Copy m heap (r 4 - 256#64) (r 4 - 256#64) 192) (more : xs.length < goal)
    (small : 24 * goal ≤ largeLimit) (room : Room H heap (units (24 * goal)))
    (u4 : u 4 = r 4 - 312#64) (df : Forward u) :
    Leads p lib ⟨coreAMD64ReadTxBase + 1223#64, u, g, heap, fs⟩
      (ItemsReady p lib H fs kind v l r m a b h size n goal bs c xs k rest) := by
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨pairSlot, itemSlot, inputSlot, goalSlot, countSlot⟩ := slots
  have first := s.first
  have last : readLE heap (h + 8#64) 8 = d + BitVec.ofNat 64 (24 * xs.length) := s.last
  have stop : readLE heap (h + 16#64) 8 = d + BitVec.ofNat 64 (24 * xs.length) := s.stop
  have bound : 24 * goal ≤ 268435456 := small
  have code' := code .readTx
  x_run code'
  have count : ((d + BitVec.ofNat 64 (24 * xs.length) - d).sshiftRight 3 *
      12297829382473034411#64).toNat = xs.length := by
    rw [add_sub_cancel_word, item_count (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have goalWord : (BitVec.ofNat 64 goal).toNat = goal := toNat_small (by omega)
  rw [count, goalWord]
  refine leads_branch (fun _ => ?_) fun no => absurd more no
  x_run code'
  have some : 0 < 24 * goal := by omega
  have got : H.Owned heap (r 4 - 4824#64) 4760 :=
    taken_part (s.since.owned owns.stack) (by region)
  refine leads_pause (known := fun out =>
    Changes [(r 4 - 320#64, 8), (r 4 - 296#64, 8), (r 4 - 272#64, 8)] heap out ∧
    readLE out (r 4 - 296#64) 8 = d + BitVec.ofNat 64 (24 * xs.length) ∧
    readLE out (r 4 - 320#64) 8 = 2145033#64 ∧ ParseHost p lib H fs kind v out)
    ⟨by region, by x_fact, by x_fact, env⟩ fun m0 ⟨stores, itemAt, ret, env⟩ => ?_
  refine leads_since (H := H) (S := [(r 4 - 4824#64, 4760)]) (by simpa using got)
    (changes_parts stores (by simpa using ⟨by region, by region, by region⟩)) fun now => ?_
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  x_heap (leads_new (n := 24 * goal) heaps (small := small) (some := some)
    (size := by
      simp only [↓readPut]
      exact item_size goal)
    (room := (room.still now).less le_rfl)) with q m1 same' keeps grant
  rw [show r 4 + 18446744073709547200#64 = r 4 - 4416#64 by x_fact] at grant
  have grant0 := grant
  have grant := grant_after (m := heap) (T := [(r 4 - 4824#64, 4760)]) (by region)
    (by simpa using got) grant (by simpa using by region)
  have block := RowBlock.granted (fun x own => user_low own) now grant0 some
  have new := unused_grant grant
  have used := s.since.owned owns.stack
  have offStack : Apart (h, 24) (r 4 - 4824#64, 4832) := three.symm
  have locals : Copy m0 m1 (r 4 - 312#64) (r 4 - 312#64) 248 :=
    keeps_copy grant0.keeps (now.owned (taken_part used
      (show Part (r 4 - 312#64, 248) _ by region))) (by simpa using by region)
  have header := keeps_copy grant0.keeps (now.owned (s.since.owned owns.object))
    (by simpa using (offStack.mono_right (by region : Part (r 4 - 4416#64, 4096) _)).symm)
  have header' : Copy heap m1 h h 24 := copy_trans header (changes_copy stores (by
    simpa using ⟨(offStack.mono_right (by region : Part (r 4 - 320#64, 8) _)).symm,
      (offStack.mono_right (by region : Part (r 4 - 296#64, 8) _)).symm,
      (offStack.mono_right (by region : Part (r 4 - 272#64, 8) _)).symm⟩))
  have offCallee : Apart (r 4 - 4416#64, 4096) (r 4 - 312#64, 248) := by region
  have copied {x : Word} {count : Nat} (part : Part (x, count) (r 4 - 312#64, 248))
      (apart : Apart (r 4 - 320#64, 8) (x, count) ∧ Apart (r 4 - 296#64, 8) (x, count) ∧
        Apart (r 4 - 272#64, 8) (x, count)) : Copy heap m1 x x count := by
    have inside : Part (x, count) (r 4 - 4824#64, 4832) := part.trans (by region)
    have callee : Apart (r 4 - 4416#64, 4096) (x, count) := offCallee.mono_right part
    refine copy_trans (keeps_copy grant0.keeps (now.owned (taken_part used inside))
      (by simpa using callee)) (changes_copy stores (by simpa using apart))
  have inputSlot' : readLE m1 (r 4 - 288#64) 8 = h - 80#64 := by x_fact
  have first' : readLE m1 h 8 = d := by x_fact
  have last' : readLE m1 (h + 8#64) 8 = d + BitVec.ofNat 64 (24 * xs.length) := by x_fact
  have stop' : readLE m1 (h + 16#64) 8 = d + BitVec.ofNat 64 (24 * xs.length) := by x_fact
  have pairAt := copied (x := r 4 - 304#64) (count := 8) (by region)
    ⟨by region, by region, by region⟩
  have rest1 := copied (x := r 4 - 288#64) (count := 16) (by region)
    ⟨by region, by region, by region⟩
  have rest2 := copied (x := r 4 - 264#64) (count := 8) (by region)
    ⟨by region, by region, by region⟩
  have item1 : readLE m1 (r 4 - 296#64) 8 = d + BitVec.ofNat 64 (24 * xs.length) := by x_fact
  have slots1 : ItemSlots r h (d + BitVec.ofNat 64 (24 * xs.length)) goal n m1 :=
    ⟨by x_fact, item1, inputSlot', by x_fact, by x_fact⟩
  have same1 : Copy m m1 (r 4 - 256#64) (r 4 - 256#64) 192 :=
    copy_trans (copied (by region) ⟨by region, by region, by region⟩) same
  have code' := env.code .readTx
  x_run code'
  have low : d.toNat + 24 * xs.length < 2 ^ 63 := s.block.low
  have words : 24 * goal < 2 ^ 63 := by omega
  have apart := new.apart s.block.taken
  refine leads_branch (fun none => ?_) fun some' => ?_
  · have zero : xs.length = 0 := by
      by_contra pos
      have ends := offsets_ne (b := d) (o := 0) (q := 24 * xs.length) (by omega) (by omega)
      rw [BitVec.add_zero] at ends
      exact ends (by first | exact none | exact none.symm)
    refine itemDrop (e := q 0) (m1 := m1) site owns s le_rfl more more words env grant
      (fun _ _ => rfl) (fun i lt => absurd lt (by omega)) stop' slots1 same1 ?_ ?_ ?_ ?_ ?_ ?_
    · x_fact
    · x_fact
    · rw [← add_sub_cancel_word d (BitVec.ofNat 64 (24 * xs.length))]
      x_fact
    · x_fact
    · rw [← item_size goal]
      x_fact
    · x_fact
  · have pos : xs.length ≠ 0 := fun zero => some' (by rw [zero]; simp)
    have source := s.block.owned.toShown
    have target := (RowBlock.granted (fun x own => user_low own) now grant0 some).owned
    x_run code' 2168
    refine (itemShift (n := xs.length) (cap := goal) (b := d) (c := q 0) (start := m1)
      (xs.length - 1) (i := 0) (by omega) env source target more.le (by omega) apart
      (fun _ _ => rfl) (fun i lt => absurd lt (by omega)) ?_ ?_ ?_ (u0 := ?_)
      (fun _ _ => rfl) ?_).bind fun t done => ?_
    · simp [put]
    · simp [put]
    · simp [put]
    · x_fact
    obtain ⟨pc, q2, g2, m2, seg⟩ := t
    obtain ⟨at_, tls, shift, copied2, held, df2, env2⟩ := done
    dsimp only at at_ tls shift copied2 held df2 env2
    subst at_ seg
    change Keeps itemHeld q2 _ at held
    have moved (i : Nat) (lt : i < xs.length) : Moved itemLayout.live 24 m1 m2
        (q 0 + BitVec.ofNat 64 (24 * i)) (d + BitVec.ofNat 64 (24 * i)) := fun j lt' _ => by
      rw [BitVec.add_assoc, BitVec.add_assoc]
      simp only [Tokenizer.word, ← BitVec.ofNat_add]
      exact copied2 (24 * i + j) (by omega)
    have blockStack := new.apart used
    have blockHeader := new.apart (s.since.owned owns.object)
    have stop2 : readLE m2 (h + 16#64) 8 = d + BitVec.ofNat 64 (24 * xs.length) := by
      have keeps := changes_copy shift (a := h + 16#64) (n := 8)
        (by simpa using blockHeader.mono_right (by region : Part (h + 16#64, 8) (h, 24)))
      x_fact
    have locals2 : Copy m1 m2 (r 4 - 312#64) (r 4 - 312#64) 248 :=
      changes_copy shift (by
        simpa using blockStack.mono_right
          (by region : Part (r 4 - 312#64, 248) (r 4 - 4824#64, 4832)))
    have slots2 : ItemSlots r h (d + BitVec.ofNat 64 (24 * xs.length)) goal n m2 :=
      slots1.copied (changes_copy shift (by
        simpa using blockStack.mono_right
          (by region : Part (r 4 - 304#64, 48) (r 4 - 4824#64, 4832))))
    have same2 : Copy m m2 (r 4 - 256#64) (r 4 - 256#64) 192 :=
      copy_trans (changes_copy shift (by
        simpa using blockStack.mono_right
          (by region : Part (r 4 - 256#64, 192) (r 4 - 4824#64, 4832)))) same1
    refine itemDrop (e := q 0) (m1 := m1) site owns s le_rfl more more words env2 grant
      (changes_parts shift (by simp [Part.refl])) moved stop2 slots2 same2 ?_ ?_ ?_ ?_ ?_ df2
    · rw [held 3 (by simp)]
      simp [put]
    · rw [held 4 (by simp)]
      x_fact
    · rw [held 5 (by simp), ← add_sub_cancel_word d (BitVec.ofNat 64 (24 * xs.length))]
      x_fact
    · rw [held 7 (by simp)]
      simp [put]
    · rw [held 12 (by simp), ← item_size goal]
      x_fact

end BtcLean.Impl.ISA.X86.Parse
