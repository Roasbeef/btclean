import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.HeightCopy
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Expected
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.SignTest
import BtcLean.Impl.ISA.X86.Chain.CopyLoop

/-!
  # The script for the height in ContextualCheckBlock of Core on x86-64

  Checked claims:
  * `pushLength`: the function appends the number of bytes to the empty script.
  * `copyBytes`: it appends the bytes.
  * `dropBytes`: it frees the block of the bytes.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (HeldBlock Later Since TempScript add_sub_cancel_word
  changes_copy changes_frozen changes_parts keeps_copy owned_slice part_slice shown_slice
  taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain.ContextBlock (height_text)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs b : Word}
  {m heap : Memory} {r u : Nat → Word} {g : Flags} {n cap spent : Nat} {bytes : List UInt8}
  {post : State → Prop}

/-- The number of bytes fits a byte. -/
theorem byte_small {k : Nat} (few : k ≤ 8) :
    ((BitVec.ofNat 64 k).setWidth 8).setWidth 64 = BitVec.ofNat 64 k := by
  interval_cases k <;> decide

/-- The size of the script stays small. -/
theorem total_small {k : Nat} (few : k ≤ 5) :
    ((BitVec.ofNat 64 k + 1#64).setWidth 32).toNat ≤ 28 ∧
      (1#32 + (BitVec.ofNat 64 k).setWidth 32).setWidth 64 = BitVec.ofNat 64 (k + 1) := by
  interval_cases k <;> decide

/-- What a call keeps while the function appends to the script, whose size is `l`. -/
def Script (r : Nat → Word) (cap : Nat) (l : Word) (heap : Memory) : Prop :=
  readLE heap (r 4 - 800#64) 8 = r 1 ∧ readLE heap (r 4 - 792#64) 8 = r 2 ∧
    readLE heap (r 4 - 760#64) 8 = .ofNat 64 cap ∧ readLE heap (r 4 - 412#64) 4 = l

set_option maxRecDepth 65536 in
/-- The function appends the number of bytes. -/
theorem pushLength (host : Host p lib fs)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552)
    (now : Spelled p H r m spent bytes b cap u heap) (some : 0 < bytes.length)
    (few : bytes.length ≤ 5)
    (next : ∀ u g heap, Desk p r u heap →
      HeldBlock (user p) H (room r) m spent bytes b cap heap →
      readLE heap (r 4 - 760#64) 8 = .ofNat 64 cap →
      readLE heap (r 4 - 768#64) 8 = .ofNat 64 bytes.length →
      readLE heap (r 4 - 412#64) 4 = 1#64 →
      readLE heap (r 4 - 440#64) 1 = .ofNat 64 bytes.length → u 0 = 1#64 →
      u 1 = b + .ofNat 64 bytes.length → u 3 = b → u 13 = 0#64 → u 14 = r 4 - 440#64 →
      u 15 = .ofNat 64 bytes.length →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 2166#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 2064#64, u, g, heap, fs⟩ post := by
  have ⟨⟨code, index, manager, u4, u5, u12, df⟩, held, script, size, count, u0, u1, u2, u3, u8, u13,
    u15⟩ := now
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .contextualCheckBlock
  have old : Later (user p) heap heap := .refl
  have small : (BitVec.ofNat 64 bytes.length).toNat = bytes.length := toNat_small (by omega)
  x_run code'
  refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
  x_run code'
  x_run code'
  x_run code'
  have byte := byte_small (show bytes.length ≤ 8 by omega)
  have whole := taken_part stackTaken (show Part (r 4 - 17544#64, 17480) _ by region)
  simp only [byte] at code old ⊢
  refine leads_pause (known := fun fin => Linked p CoreBlockAMD64.image fin ∧
    HeldBlock (user p) H (room r) m spent bytes b cap fin ∧ Script r cap 0#64 fin ∧
    readLE fin (r 4 - 768#64) 8 = .ofNat 64 bytes.length ∧
    readLE fin (r 4 - 776#64) 1 = .ofNat 64 bytes.length ∧
    readLE fin (r 4 - 744#64) 8 = b + .ofNat 64 bytes.length ∧
    readLE fin (r 4 - 752#64) 8 = r 4 - 440#64 ∧ readLE fin (r 4 - 816#64) 8 = 4320421#64)
    ⟨by assumption, held.stack whole (R := [(r 4 - 816#64, 8), (r 4 - 776#64, 40)]) (by region)
      (by simpa using ⟨by region, by region⟩) old,
      ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩, by x_fact, by
        x_fact
        rw [BitVec.ushiftRight_zero, byte], by x_fact, by x_fact, by x_fact⟩ ?_
  clear now code code' old index manager script size count held
  rintro mid ⟨code, held, ⟨index, manager, size, script⟩, count, slot1, slot2, slot3, ret⟩
  have old : Later (user p) mid mid := .refl
  have none : (0 : Nat) < 2 ^ 64 := by omega
  x_call (leads_move (n := 0) (al := 1) (be := 1) host.bytes) with q out changes _
  have code' := code .contextualCheckBlock
  x_run code' 2166
  simp only [byte] at code old ⊢
  refine leads_pause (known := fun fin => Linked p CoreBlockAMD64.image fin ∧
    HeldBlock (user p) H (room r) m spent bytes b cap fin ∧ Script r cap 1#64 fin ∧
    readLE fin (r 4 - 768#64) 8 = .ofNat 64 bytes.length ∧
    readLE fin (r 4 - 440#64) 1 = .ofNat 64 bytes.length)
    ⟨by assumption, held.stack whole
      (R := [(r 4 - 440#64, 32), (r 4 - 4912#64, 4096)]) (by region)
      (by simpa using ⟨by region, by region⟩) old,
      ⟨by x_fact, by x_fact, by x_fact, by x_fact; rfl⟩, by x_fact, by
        x_fact
        rw [BitVec.ushiftRight_zero, byte]⟩ ?_
  rintro fin ⟨code, held, ⟨index, manager, size, script⟩, count, first⟩
  refine next _ _ fin ⟨code, index, manager, ?_, ?_, ?_, ?_⟩ held size count script first
    ?_ ?_ ?_ ?_ ?_ ?_
  all_goals x_fact

set_option maxRecDepth 65536 in
/-- The function gets ready to append the bytes. -/
theorem copyStart (host : Host p lib fs)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552) (some : 0 < bytes.length)
    (few : bytes.length ≤ 5) (desk : Desk p r u heap)
    (held : HeldBlock (user p) H (room r) m spent bytes b cap heap)
    (size : readLE heap (r 4 - 760#64) 8 = .ofNat 64 cap)
    (count : readLE heap (r 4 - 768#64) 8 = .ofNat 64 bytes.length)
    (script : readLE heap (r 4 - 412#64) 4 = 1#64)
    (first : readLE heap (r 4 - 440#64) 1 = .ofNat 64 bytes.length)
    (u0 : u 0 = 1#64) (u1 : u 1 = b + .ofNat 64 bytes.length) (u3 : u 3 = b) (u13 : u 13 = 0#64)
    (u14 : u 14 = r 4 - 440#64) (u15 : u 15 = .ofNat 64 bytes.length)
    (next : ∀ u g heap, Desk p r u heap →
      HeldBlock (user p) H (room r) m spent bytes b cap heap →
      readLE heap (r 4 - 760#64) 8 = .ofNat 64 cap →
      readLE heap (r 4 - 412#64) 4 = .ofNat 64 (bytes.length + 1) →
      readLE heap (r 4 - 440#64) 1 = .ofNat 64 bytes.length →
      u 1 = .ofNat 64 bytes.length → u 3 = b → u 8 = r 4 - 439#64 → u 13 = 0#64 →
      u 14 = r 4 - 440#64 →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 2248#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 2166#64, u, g, heap, fs⟩ post := by
  have ⟨code, index, manager, u4, u5, u12, df⟩ := desk
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .contextualCheckBlock
  have old : Later (user p) heap heap := .refl
  have whole := taken_part stackTaken (show Part (r 4 - 17544#64, 17480) _ by region)
  x_run code'
  x_run code'
  refine leads_branch (fun yes => absurd yes (Nat.not_lt.mpr (total_small few).1)) fun _ => ?_
  x_run code'
  refine leads_pause (known := fun fin => Linked p CoreBlockAMD64.image fin ∧
    HeldBlock (user p) H (room r) m spent bytes b cap fin ∧
    Script r cap 1#64 fin ∧
    readLE fin (r 4 - 440#64) 1 = .ofNat 64 bytes.length ∧
    readLE fin (r 4 - 776#64) 8 = b + .ofNat 64 bytes.length ∧
    readLE fin (r 4 - 768#64) 8 = r 4 - 439#64 ∧ readLE fin (r 4 - 816#64) 8 = 4320506#64)
    ⟨by assumption, held.stack whole (R := [(r 4 - 816#64, 8), (r 4 - 776#64, 40)]) (by region)
      (by simpa using ⟨by region, by region⟩) old,
      ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩, by x_fact, by x_fact, by x_fact,
      by x_fact⟩ ?_
  clear code code' old index manager script size count held first desk
  rintro mid ⟨code, held, ⟨index, manager, size, script⟩, first, slot1, slot2, ret⟩
  have old : Later (user p) mid mid := .refl
  have none : (0 : Nat) < 2 ^ 64 := by omega
  have area : Owned (reads p) (writes p) 1 (r 4 - 439#64, 27) := by region
  have dst := owned_slice area (o := bytes.length) (k := 0) (by omega)
  have part := part_slice (a := r 4 - 439#64) (o := bytes.length) (k := 0) (n := 27) (by omega)
  simp only [subLiteral, BitVec.add_assoc] at dst part
  x_call (leads_move (n := 0) (al := 1) (be := 1) host.bytes) with q out changes _
  have total := (total_small few).2
  have small : (BitVec.ofNat 64 bytes.length).toNat = bytes.length := toNat_small (by omega)
  have code' := code .contextualCheckBlock
  x_run code' 2248
  refine leads_branch (fun yes => ?_) fun _ => ?_
  · exfalso
    clear * - yes some few
    bv_omega
  x_run code' 2248
  simp only [total, add_sub_cancel_word] at code old ⊢
  refine leads_have (fun fin => Changes [(r 4 - 440#64, 32), (r 4 - 4912#64, 4096)] mid fin)
    (changes_parts (rs := [(r 4 - 412#64, 4), (r 4 - 4912#64, 4096),
      (r 4 + (18446744073709551177#64 + BitVec.ofNat 64 bytes.length), 0)]) (by region)
      (by simpa using ⟨.inl (by region), .inr (by region), .inl (part.trans (by region))⟩))
    fun gone => ?_
  refine leads_pause (known := fun fin => Linked p CoreBlockAMD64.image fin ∧
    HeldBlock (user p) H (room r) m spent bytes b cap fin ∧
    Script r cap (.ofNat 64 (bytes.length + 1)) fin ∧
    readLE fin (r 4 - 440#64) 1 = .ofNat 64 bytes.length)
    ⟨by assumption, held.stack whole gone (by simpa using ⟨by region, by region⟩) old,
      ⟨by x_fact, by x_fact, by x_fact, by
        x_fact
        rw [BitVec.ushiftRight_zero, (count_small (k := bytes.length + 1) (by omega)).2]⟩,
      by x_fact⟩ ?_
  rintro fin ⟨code, held, ⟨index, manager, size, script⟩, first⟩
  refine next _ _ fin ⟨code, index, manager, ?_, ?_, ?_, ?_⟩ held size script first ?_ ?_ ?_ ?_ ?_
  all_goals x_fact

/-- The registers of the loop before the byte `i`. -/
private def Looping (r v : Nat → Word) (b : Word) (n i : Nat) (u : Nat → Word) : Prop :=
  u 1 = .ofNat 64 n ∧ u 3 = b ∧ u 8 = r 4 - 439#64 ∧ u 13 = .ofNat 64 i ∧
    Keeps [4, 5, 12, 14, 48] u v

set_option maxRecDepth 65536 in
/-- One round of the loop. -/
private theorem round {v : Nat → Word} {n i : Nat} (lt : i < n) (small : n < 2 ^ 64)
    (code : Linked p CoreBlockAMD64.image heap)
    (source : Shown (reads p) 1 (b + BitVec.ofNat 64 i, 1))
    (dst : Owned (reads p) (writes p) 1 (r 4 - 439#64 + BitVec.ofNat 64 i, 1))
    (now : Looping r v b n i u) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 2248#64, u, g, heap, fs⟩ fun t =>
      t.pc = (if i + 1 = n then coreAMD64ContextualCheckBlockBase + 2266#64
        else coreAMD64ContextualCheckBlockBase + 2248#64) ∧ t.fsBase = fs ∧
      Changes [(r 4 - 439#64 + BitVec.ofNat 64 i, 1)] heap t.mem ∧
      readLE t.mem (r 4 - 439#64 + BitVec.ofNat 64 i) 1 =
        readLE heap (b + BitVec.ofNat 64 i) 1 ∧ Looping r v b n (i + 1) t.regs := by
  obtain ⟨u1, u3, u8, u13, kept⟩ := now
  have code' := code .contextualCheckBlock
  x_run code' 2248 2266
  have step : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := (BitVec.ofNat_add ..).symm
  rw [step]
  refine .done ⟨?_, rfl, by dsimp only; region, by dsimp only; x_fact; exact clip_byte _ _,
    by dsimp only; x_fact,
    by dsimp only; x_fact, by dsimp only; x_fact, by dsimp only; x_fact, by dsimp only; x_keeps⟩
  by_cases last : i + 1 = n
  · rw [ite_eq_left last, ite_eq_left (by rw [last])]
    rfl
  · rw [ite_eq_right last, ite_eq_right fun same =>
      last ((ofNat_same small (by omega)).mp same).symm]
    rfl

/-- The loop copies the bytes. -/
theorem copyBytes (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552) (some : 0 < bytes.length)
    (few : bytes.length ≤ 5) (desk : Desk p r u heap)
    (held : HeldBlock (user p) H (room r) m spent bytes b cap heap)
    (size : readLE heap (r 4 - 760#64) 8 = .ofNat 64 cap)
    (script : readLE heap (r 4 - 412#64) 4 = .ofNat 64 (bytes.length + 1))
    (first : readLE heap (r 4 - 440#64) 1 = .ofNat 64 bytes.length)
    (u1 : u 1 = .ofNat 64 bytes.length) (u3 : u 3 = b) (u8 : u 8 = r 4 - 439#64)
    (u13 : u 13 = 0#64) (u14 : u 14 = r 4 - 440#64)
    (next : ∀ u g heap, Desk p r u heap →
      HeldBlock (user p) H (room r) m spent bytes b cap heap →
      readLE heap (r 4 - 760#64) 8 = .ofNat 64 cap →
      TempScript (user p) H (r 4 - 440#64) (UInt8.ofNat bytes.length :: bytes) (r 4 - 440#64)
        heap → u 3 = b → u 14 = r 4 - 440#64 →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 2266#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 2248#64, u, g, heap, fs⟩ post := by
  have ⟨code, index, manager, u4, u5, u12, df⟩ := desk
  have whole := taken_part stackTaken (show Part (r 4 - 17544#64, 17480) _ by region)
  have gap := held.fresh.apart whole
  have area : Owned (reads p) (writes p) 1 (r 4 - 439#64, 27) := by region
  have dst : Owned (reads p) (writes p) 1 (r 4 - 439#64, bytes.length) := by
    have := owned_slice area (o := 0) (k := bytes.length) (by omega)
    rwa [BitVec.add_zero] at this
  have source : Shown (reads p) 1 (b, bytes.length) := by
    have := shown_slice held.own.toShown (o := 0) (k := bytes.length) (by have := held.fit; omega)
    rwa [BitVec.add_zero] at this
  have partD : Part (r 4 - 439#64, bytes.length) (r 4 - 440#64, 28) :=
    (Part.head (show bytes.length ≤ 27 by omega)).trans (by region)
  have wrap : (r 4 - 439#64).toNat + bytes.length < 2 ^ 64 := by
    have : (r 4 - 439#64).toNat + 27 ≤ 2 ^ 64 := area.read.1
    omega
  have apart : Apart (r 4 - 439#64, bytes.length) (b, bytes.length) :=
    ((gap.mono (.head held.fit)).mono_right (partD.trans (by region))).symm
  refine from_there (leads_byteLoop (done := coreAMD64ContextualCheckBlockBase + 2266#64)
    (R := fun i w => Looping r u b bytes.length i w) some
    (fun i w g mem lt same src dst now => round lt (by omega) (code.frozen same) src dst now) source
    held.text apart dst wrap ⟨u1, u3, u8, u13, fun _ _ => rfl⟩)
    fun w g out ⟨stores, text, now⟩ => ?_
  obtain ⟨_, w3, _, _, kept⟩ := now
  have still : Later (user p) heap out :=
    changes_frozen (p := user p) stores (by simpa using dst.write)
  have stores' : Changes [(r 4 - 439#64, 27)] heap out :=
    changes_parts stores (by simpa using Part.head (show bytes.length ≤ 27 by omega))
  have box : Owned (reads p) (writes p) 1 (r 4 - 440#64, 32) := by region
  refine next w g out ⟨code.frozen still, by x_fact, by x_fact, ?_, ?_, ?_, ?_⟩ (held.stack whole
    stores' (by simpa using by region) still) (by x_fact) (height_text box few ?_ (by x_fact) ?_)
    w3 ?_
  · exact (kept 4 (by simp)).trans u4
  · exact (kept 5 (by simp)).trans u5
  · exact (kept 12 (by simp)).trans u12
  · unfold Forward
    rw [kept 48 (by simp)]
    exact df
  · rw [show r 4 - 440#64 + 28#64 = r 4 - 412#64 from by bv_omega]
    x_fact
  · rwa [show r 4 - 440#64 + 1#64 = r 4 - 439#64 from by bv_omega]
  · exact (kept 14 (by simp)).trans u14

set_option maxRecDepth 65536 in
/-- The function frees the block. -/
theorem dropBytes (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552) {script : List UInt8}
    (short : script.length ≤ 28) (desk : Desk p r u heap)
    (held : HeldBlock (user p) H (room r) m spent bytes b cap heap)
    (size : readLE heap (r 4 - 760#64) 8 = .ofNat 64 cap)
    (text : TempScript (user p) H (r 4 - 440#64) script (r 4 - 440#64) heap) (u3 : u 3 = b)
    (u14 : u 14 = r 4 - 440#64)
    (next : ∀ u g heap, Expected p H r m spent script u heap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1427#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 2266#64, u, g, heap, fs⟩ post := by
  have ⟨code, index, manager, u4, u5, u12, df⟩ := desk
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have whole := taken_part stackTaken (show Part (r 4 - 17544#64, 17480) _ by region)
  have code' := code .contextualCheckBlock
  have old : Later (user p) heap heap := .refl
  have small : cap < 2 ^ 64 := by have := held.small; unfold largeLimit at this; omega
  x_run code'
  refine leads_pause (known := fun fin => Linked p CoreBlockAMD64.image fin ∧
    HeldBlock (user p) H (room r) m spent bytes b cap fin ∧
    TempScript (user p) H (r 4 - 440#64) script (r 4 - 440#64) fin ∧
    readLE fin (r 4 - 800#64) 8 = r 1 ∧ readLE fin (r 4 - 792#64) 8 = r 2 ∧
    readLE fin (r 4 - 816#64) 8 = 4320567#64)
    ⟨by assumption, held.stack whole (R := [(r 4 - 816#64, 8)]) (by region)
      (by simpa using by region) old, text.copied short (changes_copy
      (rs := [(r 4 - 816#64, 8)]) (by region) (by simpa using by region)), by x_fact, by x_fact,
      by x_fact⟩ ?_
  clear code code' old index manager size held text desk
  rintro mid ⟨code, held, text, index, manager, ret⟩
  have old : Later (user p) mid mid := .refl
  have live := held.live
  x_heap (leads_delete (n := cap) heaps) with q out same keeps release
  rw [show r 4 + 18446744073709546704#64 = r 4 - 4912#64 from by bv_omega] at keeps release
  have gap := held.fresh.apart whole
  have one := held.since.owned (taken_part stackTaken (show Part (r 4 - 440#64, 32) _ by region))
  have two := held.since.owned (taken_part stackTaken (show Part (r 4 - 800#64, 16) _ by region))
  have object : Copy mid out (r 4 - 440#64) (r 4 - 440#64) 32 :=
    keeps_copy keeps one (by simpa using ⟨by region, by region⟩)
  have slots : Copy mid out (r 4 - 800#64) (r 4 - 800#64) 16 :=
    keeps_copy keeps two (by simpa using ⟨by region, by region⟩)
  replace index : readLE out (r 4 - 800#64) 8 = r 1 := by x_fact
  replace manager : readLE out (r 4 - 792#64) 8 = r 2 := by x_fact
  have low : Part (r 4 - 4912#64, 4096) (room r) := by region
  have code' := code .contextualCheckBlock
  clear slots ret
  x_run code' 1427
  refine next _ _ out ⟨⟨code, index, manager, ?_, ?_, ?_, ?_⟩, text.copied short object, short,
    held.since.trans (d := 0) (Since.release release) (by simpa using ⟨held.some, held.fresh⟩)
      (by simpa using .inl low), held.same.trans old, ?_⟩
  all_goals x_fact

/-- The function moves the bytes to the script and frees their block. -/
theorem heightEnd (host : Host p lib fs) (heaps : lib.Covers (heapLibrary (native H)))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544))
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552) (some : 0 < bytes.length)
    (few : bytes.length ≤ 5) (now : Spelled p H r m spent bytes b cap u heap)
    (next : ∀ u g heap,
      Expected p H r m spent (UInt8.ofNat bytes.length :: bytes) u heap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 1427#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 2064#64, u, g, heap, fs⟩ post := by
  refine pushLength host stack stackTaken now some few
    fun u g heap desk held size count script first u0 u1 u3 u13 u14 u15 => ?_
  refine copyStart host stack stackTaken some few desk held size count script first u0 u1 u3 u13 u14
    u15 fun u g heap desk held size script first u1 u3 u8 u13 u14 => ?_
  refine copyBytes stack stackTaken some few desk held size script first u1 u3 u8 u13 u14
    fun u g heap desk held size text u3 u14 => ?_
  exact dropBytes host heaps stack stackTaken (by rw [List.length_cons]; omega) desk held size text
    u3 u14 next

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
