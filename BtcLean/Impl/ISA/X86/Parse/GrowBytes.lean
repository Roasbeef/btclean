import BtcLean.Impl.ISA.RV64.Parse.ItemBlock
import BtcLean.Impl.ISA.RV64.Parse.RowsGrow
import BtcLean.Impl.ISA.X86.Parse.ParseHost
import BtcLean.Impl.ISA.X86.Parse.Parsed
import BtcLean.Impl.ISA.X86.Parse.ReaderFrame
import BtcLean.Impl.ISA.X86.Parse.RowsGrow

/-!
  # Bytes for a new witness item in Core on x86-64

  Checked claims:
  * `leads_growBytes`: `vector<unsigned char>::_M_default_append` on an empty
    vector gives it a new block of the requested size.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part part_slice owned_slice changes_copy keeps_copy
  changes_parts)
open BtcLean.Impl.ISA.RV64.Parse (Room ItemBlock RowBlock)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v o d : Word}
  {n : Nat} {m heap : Memory} {r u : Nat → Word} {f g : Flags}

/-- The outcome on an empty vector. -/
abbrev BytesGrown (H : Heap (UserData p)) (r : Nat → Word) (f : Flags) (m : Memory) (fs o : Word)
    (n : Nat) : State → Prop :=
  Handed H ⟨coreAMD64GrowBytesBase, r, f, m, fs⟩ [(o, 24), (r 4 - 4200#64, 4200)] fun _ heap =>
    Since H [] [(o, 24), (r 4 - 4200#64, 4200)] (units n) m heap ∧ ∃ d, ItemBlock H m o d n heap

set_option maxRecDepth 65536 in
/-- The stores to the header and the return. -/
private theorem growBytesEnd (env : ParseHost p lib H fs kind v heap)
    (link : Canonical (readLE m (r 4) 8))
    (object : Owned (reads p) (writes p) 8 (o, 24)) (gap : Apart (r 4 - 4200#64, 4208) (o, 24))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4200#64, 4208))
    (taken : H.Owned m o 24) (frame : ReaderFrame r v (readLE m (r 4) 8) heap)
    (size : readLE heap (r 4 - 80#64) 8 = BitVec.ofNat 64 n)
    (since : Since H [] [(o, 24), (r 4 - 4200#64, 4200)] (units n) m heap)
    (block : RowBlock H m d n heap) (u4 : u 4 = r 4 - 88#64) (u5 : u 5 = d) (u12 : u 12 = o)
    (u15 : u 15 = BitVec.ofNat 64 n) (df : Forward u) :
    Leads p lib ⟨coreAMD64GrowBytesBase + 194#64, u, g, heap, fs⟩ (BytesGrown H r f m fs o n) := by
  have ⟨host, _, _, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨_, value⟩ := known
  have code' := code .growBytes
  have ⟨s0, s15, s14, s13, s12, s5, s3, sg⟩ := frame
  x_run code'
  refine leads_pause (known := fun out => Changes [(o, 24)] heap out ∧ readLE out o 8 = d ∧
    readLE out (o + 8#64) 8 = d + BitVec.ofNat 64 n ∧
    readLE out (o + 16#64) 8 = d + BitVec.ofNat 64 n ∧ ReaderFrame r v (readLE m (r 4) 8) out ∧
    ParseHost p lib H fs kind v out)
    ⟨by region, by x_fact, by x_fact, by x_fact, by constructor <;> x_fact, env⟩
    fun out ⟨stores, first, last, stop, frame, env⟩ => ?_
  have step := Since.changes (H := H) stores (by simpa using since.owned taken)
  have all := since.inside step (by simp [Covered, Part.refl])
  have ⟨s0, s15, s14, s13, s12, s5, s3, sg⟩ := frame
  have code' := env.code .growBytes
  x_run code'
  exact handed_back rfl (by x_fact) (by x_keeps) (by x_fact) all.keeps
    ⟨all, d, first, last, stop, block.since step⟩

/-- Stores to the new block and below the frame. -/
private theorem bytes_step {S : List (Word × Nat)} {w : Word} {m2 out : Memory}
    (stackTaken : H.Owned m (r 4 - 4200#64) 4208) (frame : ReaderFrame r v w m2)
    (size : readLE m2 (r 4 - 80#64) 8 = BitVec.ofNat 64 n)
    (before : Since H [] [(o, 24), (r 4 - 4200#64, 4200)] (units n) m m2)
    (block : RowBlock H m d n m2) (changes : Changes S m2 out)
    (inside : ∀ s ∈ S, Part s (d, n) ∨ Part s (r 4 - 4200#64, 4112)) :
    Since H [] [(o, 24), (r 4 - 4200#64, 4200)] (units n) m out ∧ RowBlock H m d n out ∧
      ReaderFrame r v w out ∧ readLE out (r 4 - 80#64) 8 = BitVec.ofNat 64 n := by
  have wide : Changes [(d, n), (r 4 - 4200#64, 4112)] m2 out :=
    changes_parts changes fun s mem => (inside s mem).elim (fun part => ⟨_, .head _, part⟩)
      fun part => ⟨_, .tail _ (.head _), part⟩
  have step := Since.changes (H := H) wide (by
    simpa using ⟨block.taken, before.owned (taken_part stackTaken (by region))⟩)
  have clear : Apart (d, n) (r 4 - 80#64, 88) :=
    block.apart (taken_part stackTaken (by region))
  have saved : Copy m2 out (r 4 - 64#64) (r 4 - 64#64) 72 :=
    changes_copy wide (by
      simpa using ⟨clear.mono_right (by region), by region⟩)
  have count := changes_copy wide (a := r 4 - 80#64) (n := 8) (by
    simpa using ⟨clear.mono_right (by region), by region⟩)
  refine ⟨(before.trans step (by simp) ?_).less (by omega), block.since step,
    frame.copied saved, by x_fact⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨.inr block.fresh, .inl ⟨_, .inr rfl, by region⟩⟩

set_option maxRecDepth 65536 in
/-- `vector<unsigned char>::_M_default_append` on an empty vector. -/
theorem leads_growBytes (env : ParseHost p lib H fs kind v m)
    (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4200#64, 4208))
    (object : Owned (reads p) (writes p) 8 (o, 24)) (gap : Apart (r 4 - 4200#64, 4208) (o, 24))
    (stackTaken : H.Owned m (r 4 - 4200#64) 4208) (taken : H.Owned m o 24)
    (first : readLE m o 8 = 0#64) (last : readLE m (o + 8#64) 8 = 0#64)
    (stop : readLE m (o + 16#64) 8 = 0#64) (some : 0 < n) (small : n ≤ largeLimit)
    (r7 : r 7 = o) (r6 : r 6 = BitVec.ofNat 64 n) (room : Room H m (units n)) :
    Leads p lib ⟨coreAMD64GrowBytesBase, r, f, m, fs⟩ (BytesGrown H r f m fs o n) := by
  subst r7
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨_, value⟩ := known
  have bound : n ≤ 268435456 := small
  have code' := code .growBytes
  have num : (BitVec.ofNat 64 n).toNat = n := toNat_small (by omega)
  have clamp : (if 0 < (BitVec.ofNat 64 n).toNat then
      if (BitVec.ofNat 64 n).toNat ≤ 9223372036854775807 then BitVec.ofNat 64 n
        else 9223372036854775807#64 else 0#64) = BitVec.ofNat 64 n := by
    rw [num]
    split_ifs <;> first | rfl | omega
  x_run code'
  refine leads_branch (fun no => ?_) fun _ => ?_
  · have := congrArg BitVec.toNat no
    rw [num] at this
    exact absurd (show n = 0 from this) (by omega)
  x_run code'
  refine leads_branch (fun no => absurd no (by rw [num]; omega)) fun _ => ?_
  x_run code'
  refine leads_branch (fun no => absurd no (by rw [num]; omega)) fun _ => ?_
  x_run code'
  have got : H.Owned m (r 4 - 4200#64) 4200 := taken_part stackTaken (by region)
  refine leads_since (H := H) (S := [(r 4 - 4200#64, 4200)]) (by simpa using got)
    (by region) fun now => ?_
  x_heap (leads_new (n := n) heaps (some := some) (small := small)
    (size := by simp only [↓readPut, num]; split_ifs <;> first | rfl | omega)
    (room := (room.still now).less le_rfl)) with q m1 same keeps grant
  have grant0 := grant
  have grant := grant_after (m := m) (T := [(r 4 - 4200#64, 4200)]) (by region)
    (by simpa using got) grant (by simpa using by region)
  have block := RowBlock.granted (fun x own => user_low own) now grant0 some
  have own {q : Word} {k : Nat} (part : Part (q, k) (r 4 - 4200#64, 4208)) :=
    now.owned (taken_part stackTaken part)
  have saved := keeps_copy grant0.keeps (own (show Part (r 4 - 64#64, 72) _ by region))
    (by simpa using by region)
  have count := keeps_copy grant0.keeps (own (show Part (r 4 - 80#64, 8) _ by region))
    (by simpa using by region)
  have frame : ReaderFrame r v (readLE m (r 4) 8) m1 :=
    ReaderFrame.copied (by constructor <;> x_fact) saved
  have size : readLE m1 (r 4 - 80#64) 8 = BitVec.ofNat 64 n := by x_fact
  have before : Since H [] [(r 7, 24), (r 4 - 4200#64, 4200)] (units n) m m1 :=
    (Since.grant grant).parts (by simp [Part.refl])
  have one : Owned (reads p) (writes p) 1 (q 0, 1) := by
    simpa using owned_slice block.owned (o := 0) (k := 1) (by omega)
  have code' := code .growBytes
  x_run code'
  refine leads_pause (known := fun out => Changes [(q 0, 1)] m1 out ∧
    ParseHost p lib H fs kind v out) ⟨by region, env⟩ fun out ⟨stores, env⟩ => ?_
  obtain ⟨since, block, frame, size⟩ := bytes_step stackTaken frame size before block stores (by
    simpa using .inl (by simpa using part_slice (a := q 0) (o := 0) (k := 1) (n := n) some))
  refine leads_branch (fun single => ?_) (fun many => ?_)
  · have code' := env.code .growBytes
    x_run code'
    x_run code'
    refine growBytesEnd env link object gap stack taken frame size since block ?_ ?_ ?_ ?_ ?_
    · x_fact
    · x_fact
    · x_fact
    · rw [← clamp]; x_fact
    · x_fact
  · have code' := env.code .growBytes
    x_run code'
    have rest : Owned (reads p) (writes p) 1 (q 0 + 1#64, n - 1) :=
      owned_slice block.owned (o := 1) (by omega)
    have clear : Apart (r 4 - 4200#64, 4208) (q 0, n) := (block.apart stackTaken).symm
    have inner : Part (q 0 + 1#64, n - 1) (q 0, n) := part_slice (o := 1) (by omega)
    have ⟨_, _, _, bytes, _⟩ := env.host
    have less : BitVec.ofNat 64 n + 18446744073709551615#64 = BitVec.ofNat 64 (n - 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      rw [BitVec.ofNat_add, BitVec.add_assoc, Nat.add_sub_cancel]
      exact BitVec.add_zero _
    x_call (leads_clear (n := n - 1) bytes (small := by omega)
      (count := by simp only [↓readPut]; exact less)) with w m3 changes ⟨_, filled⟩
    have pushed : Changes [(q 0 + 1#64, n - 1), (r 4 - 4200#64, 4112)] out
        (storeLE 8 out (r 4 + -96#64) 2101191#64) := by region
    have cleared : Changes [(q 0 + 1#64, n - 1), (r 4 - 4200#64, 4112)]
        (storeLE 8 out (r 4 + -96#64) 2101191#64) m3 :=
      changes_parts changes (by
        simpa using ⟨.inl .refl, .inr (by region)⟩)
    obtain ⟨since, block, frame, size⟩ := bytes_step stackTaken frame size since block
      (pushed.trans cleared) (by simpa using ⟨.inl inner, .inr (by region)⟩)
    have code' := env.code .growBytes
    x_run code'
    x_run code'
    refine growBytesEnd env link object gap stack taken frame size since block ?_ ?_ ?_ ?_ ?_
    · x_fact
    · x_fact
    · x_fact
    · rw [← clamp]; x_fact
    · x_fact

end BtcLean.Impl.ISA.X86.Parse
