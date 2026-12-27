import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Expected
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.HeightPush

/-!
  # The copy of the height in ContextualCheckBlock of Core on RV64

  Checked claims:
  * `copyStart`, `copyBytes`: the function copies the bytes of the height behind their number.
  * `dropBytes`: it frees the block with the bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u v : Nat → Word} {cell b : Word} {n cap spent : Nat} {bytes : List UInt8}
  {post : State → Prop}

/-- One more byte in front of a string. -/
theorem spells_cons {a : Word} {x : UInt8} (one : heap a = x.toBitVec)
    (more : Spells (a + 1#64) bytes heap) : Spells a (x :: bytes) heap := by
  intro i lt
  rcases i with _ | i
  · rw [word, BitVec.add_zero]
    exact one
  · rw [List.length_cons] at lt
    have := more i (by omega)
    rw [show a + word (i + 1) = a + 1#64 + word i from by
      rw [word, word, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 i), BitVec.add_assoc]]
    exact this

/-- A short script moves with its object. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Chain.TempScript.copied {a : Word} {fin : Memory}
    (h : TempScript p H a bytes a heap) (short : bytes.length ≤ 28) (copy : Copy heap fin a a 32) :
    TempScript p H a bytes a fin := by
  refine ⟨?_, .inl ⟨short, rfl⟩, h.wrap, h.same.copied (copy_head copy (by omega))⟩
  rw [← h.size]
  exact read_copied (copy_slice copy (o := 28) (k := 4) (by omega))

/-- The script object with the length and the bytes of the height. -/
theorem height_text {a : Word} (box : Owned p.readable p.writable 1 (a, 32))
    (few : bytes.length ≤ 5)
    (size : readLE heap (a + 28#64) 4 = BitVec.ofNat 64 (bytes.length + 1))
    (first : readLE heap a 1 = BitVec.ofNat 64 bytes.length)
    (more : Spells (a + 1#64) bytes heap) :
    TempScript p H a (UInt8.ofNat bytes.length :: bytes) a heap := by
  have span : a.toNat + 32 ≤ 2 ^ 64 := box.read.1
  refine ⟨?_, .inl ⟨?_, rfl⟩, ?_, spells_cons (read_one first ?_) more⟩
  · rw [size, List.length_cons, ite_eq_left (by omega)]
  · rw [List.length_cons]
    omega
  · rw [List.length_cons]
    omega
  · clear * - few
    interval_cases bytes.length <;> decide

/-- The registers of the byte loop before the byte `i`. -/
def Copying (d b : Word) (n : Nat) (w : Nat → Word) (i : Nat) (u : Nat → Word) : Prop :=
  u 8 = d + BitVec.ofNat 64 i ∧ u 15 = b + BitVec.ofNat 64 i ∧ u 23 = d + BitVec.ofNat 64 n ∧
    Keeps [2, 3, 4, 9, 18, 19, 20, 21, 24, 26] u w

set_option maxRecDepth 65536 in
/-- One round of the byte loop. -/
theorem copyRound {d : Word} {i k : Nat} {w : Nat → Word} (code : Linked p CoreBlockRV64.image heap)
    (source : Shown p.readable 1 (b + BitVec.ofNat 64 i, 1))
    (dst : Owned p.readable p.writable 1 (d + BitVec.ofNat 64 i, 1))
    (now : Copying d b k w i u) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1562#64, u, heap⟩ fun t =>
      t.pc = (if d + BitVec.ofNat 64 (i + 1) = d + BitVec.ofNat 64 k then
        coreRV64ContextualCheckBlockBase + 1578#64
      else coreRV64ContextualCheckBlockBase + 1562#64) ∧
      Changes [(d + BitVec.ofNat 64 i, 1)] heap t.mem ∧
      readLE t.mem (d + BitVec.ofNat 64 i) 1 = readLE heap (b + BitVec.ofNat 64 i) 1 ∧
      Copying d b k w (i + 1) t.regs := by
  obtain ⟨u8, u15, u23, kept⟩ := now
  have code' := code .contextualCheckBlock
  have step (a : Word) : a + (BitVec.ofNat 64 i + 1#64) = a + BitVec.ofNat 64 (i + 1) := by
    rw [BitVec.ofNat_add]
  rv_run code' 1562 1578
  rw [step, step]
  refine .done ⟨?_, by dsimp only; region, by dsimp only; rv_fact; exact clip_byte _ _,
    by dsimp only; rv_fact, by dsimp only; rv_fact, by dsimp only; rv_fact, by dsimp only; rv_keeps⟩
  by_cases last : d + BitVec.ofNat 64 k = d + BitVec.ofNat 64 (i + 1)
  · rw [ite_eq_left last, ite_eq_left last.symm]
    rfl
  · rw [ite_eq_right last, ite_eq_right (Ne.symm last)]
    rfl

set_option maxRecDepth 65536 in
/-- The function prepares the byte loop. -/
theorem copyStart (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488) (moves : lib.Covers (moveLibrary p))
    (now : Headed p lib H cell r v m spent bytes b cap u heap) (some : 0 < bytes.length)
    (few : bytes.length ≤ 5)
    (next : ∀ u heap, Host p lib cell heap → Linked p CoreBlockRV64.image heap →
      HeldBlock p H (room r) m spent bytes b cap heap →
      readLE heap (r 2 - 792#64) 8 = b + BitVec.ofNat 64 cap →
      readLE heap (r 2 - 476#64) 4 = BitVec.ofNat 64 (bytes.length + 1) →
      readLE heap (r 2 - 504#64) 1 = BitVec.ofNat 64 bytes.length →
      u 2 = r 2 - 800#64 → u 8 = r 2 - 503#64 → u 15 = b →
      u 23 = r 2 - 503#64 + BitVec.ofNat 64 bytes.length → u 24 = r 2 - 504#64 → u 26 = b →
      Keeps steady u v →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1562#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1500#64, u, heap⟩ post := by
  obtain ⟨host, code, held, edge, script, first, u2, u16, u22, u23, u24, u25, u26, u27, kept⟩ := now
  have whole := taken_part stackTaken (show Part (r 2 - 17488#64, 17368) _ by region)
  have code' := code .contextualCheckBlock
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have old : Later p heap heap := .refl
  have gap := held.fresh.apart stackTaken
  have still := host.keep
  have ⟨_, _, more⟩ := few_words few
  have none : (0 : Nat) < 2 ^ 64 := by omega
  have one : (4294967296#64 : Word) >>> 32 = 1#64 := rfl
  have total : (BitVec.ofNat 64 (bytes.length + 1)).toNat = bytes.length + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rv_run code' 1520
  rv_run code' 1520
  rw [more, one]
  refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
  have place : 1#64 + (r 2 + 18446744073709551112#64) = r 2 + 18446744073709551113#64 := by
    bv_omega
  have area : Owned p.readable p.writable 1 (r 2 - 503#64, 27) := by region
  have end0 : Owned p.readable p.writable 1
      (r 2 + (18446744073709551113#64 + BitVec.ofNat 64 bytes.length), 0) := by
    have := owned_slice area (o := bytes.length) (k := 0) (by omega)
    rwa [show r 2 - 503#64 + BitVec.ofNat 64 bytes.length =
      r 2 + (18446744073709551113#64 + BitVec.ofNat 64 bytes.length) from by bv_omega] at this
  have part0 : Part (r 2 - 503#64 + BitVec.ofNat 64 bytes.length, 0) (r 2 - 503#64, 27) :=
    part_slice (by omega)
  rv_run code' 1522
  rw [place]
  rv_run code'
  rv_call (leads_move (n := 0) (al := 1) (be := 1) moves) with q mid changes _
  have script : readLE mid (r 2 - 476#64) 4 = 1#64 := by rv_fact
  have edge : readLE mid (r 2 - 792#64) 8 = b + BitVec.ofNat 64 cap := by rv_fact
  have slot : readLE mid (r 2 - 800#64) 8 = BitVec.ofNat 64 bytes.length := by rv_fact
  have first : readLE mid (r 2 - 504#64) 1 = BitVec.ofNat 64 bytes.length := by rv_fact
  rv_run code' 1562
  have total' : ((((1#64 + BitVec.ofNat 64 bytes.length).setWidth 32).signExtend 64 >>> 0).setWidth
      32).setWidth 64 = BitVec.ofNat 64 (bytes.length + 1) := by
    rw [more]
    clear * - few
    interval_cases bytes.length <;> decide
  rw [ite_eq_right (fun eq : b = b + BitVec.ofNat 64 bytes.length => by
    clear * - eq some few
    bv_omega)]
  refine leads_pause (known := fun fin => Changes [(r 2 - 504#64, 32), (r 2 - 4896#64, 4096),
      (r 2 - 800#64, 8)] heap fin ∧ Host p lib cell fin ∧ Linked p CoreBlockRV64.image fin ∧
      Later p heap fin ∧ readLE fin (r 2 - 792#64) 8 = b + BitVec.ofNat 64 cap ∧
      readLE fin (r 2 - 476#64) 4 = BitVec.ofNat 64 (bytes.length + 1) ∧
      readLE fin (r 2 - 504#64) 1 = BitVec.ofNat 64 bytes.length)
    ⟨by region, by assumption, by assumption, by assumption, by rv_fact, by rv_fact; exact total',
      by rv_fact⟩ ?_
  rintro fin ⟨stores, host, code, old, edge, script, first⟩
  refine next _ fin host code (held.stack whole stores (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by region, by region, by region⟩) old) edge script first ?_ ?_ ?_ ?_ ?_ ?_ ?_
  case refine_7 => rv_keeps
  case refine_4 =>
    rv_fact
    bv_omega
  all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The byte loop. -/
theorem copyBytes (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488) (some : 0 < bytes.length)
    (few : bytes.length ≤ 5) (host : Host p lib cell heap)
    (code : Linked p CoreBlockRV64.image heap)
    (held : HeldBlock p H (room r) m spent bytes b cap heap)
    (edge : readLE heap (r 2 - 792#64) 8 = b + BitVec.ofNat 64 cap)
    (script : readLE heap (r 2 - 476#64) 4 = BitVec.ofNat 64 (bytes.length + 1))
    (first : readLE heap (r 2 - 504#64) 1 = BitVec.ofNat 64 bytes.length)
    (u2 : u 2 = r 2 - 800#64) (u8 : u 8 = r 2 - 503#64) (u15 : u 15 = b)
    (u23 : u 23 = r 2 - 503#64 + BitVec.ofNat 64 bytes.length) (u24 : u 24 = r 2 - 504#64)
    (u26 : u 26 = b) (kept : Keeps steady u v)
    (next : ∀ u heap, Host p lib cell heap → Linked p CoreBlockRV64.image heap →
      HeldBlock p H (room r) m spent bytes b cap heap →
      readLE heap (r 2 - 792#64) 8 = b + BitVec.ofNat 64 cap →
      TempScript p H (r 2 - 504#64) (UInt8.ofNat bytes.length :: bytes) (r 2 - 504#64) heap →
      u 2 = r 2 - 800#64 → u 24 = r 2 - 504#64 → u 26 = b → Keeps steady u v →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1578#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1562#64, u, heap⟩ post := by
  have whole := taken_part stackTaken (show Part (r 2 - 17488#64, 17368) _ by region)
  have gap := held.fresh.apart stackTaken
  have area : Owned p.readable p.writable 1 (r 2 - 503#64, 27) := by region
  have dst : Owned p.readable p.writable 1 (r 2 - 503#64, bytes.length) := by
    have := owned_slice area (o := 0) (k := bytes.length) (by omega)
    rwa [BitVec.add_zero] at this
  have source : Shown p.readable 1 (b, bytes.length) := by
    have := shown_slice held.own.toShown (o := 0) (k := bytes.length) (by have := held.fit; omega)
    rwa [BitVec.add_zero] at this
  have partD : Part (r 2 - 503#64, bytes.length) (r 2 - 504#64, 32) :=
    (Part.head (show bytes.length ≤ 27 by omega)).trans (by region)
  have wrap : (r 2 - 503#64).toNat + bytes.length < 2 ^ 64 := by
    have : (r 2 - 503#64).toNat + 27 ≤ 2 ^ 64 := area.read.1
    omega
  have apart : Apart (r 2 - 503#64, bytes.length) (b, bytes.length) :=
    ((gap.mono (.head held.fit)).mono_right (partD.trans (by region))).symm
  refine (leads_copyLoop (done := coreRV64ContextualCheckBlockBase + 1578#64)
    (R := fun i w => Copying (r 2 - 503#64) b bytes.length u i w) some
    (fun i w mem lt same src dst now => copyRound (code.frozen same) src dst now) source held.text
    apart dst wrap ⟨?_, ?_, ?_, ?_⟩).bind ?_
  · rw [u8, BitVec.add_zero]
  · rw [u15, BitVec.add_zero]
  · exact u23
  · exact fun _ _ => rfl
  rintro ⟨pc, w, out⟩ ⟨at_, stores, text, u8, u15, u23, kept'⟩
  dsimp only at at_ stores text u8 u15 u23 kept'
  subst at_
  have still := changes_frozen (p := p) stores (by simpa using dst.write)
  have old : Later p heap out := still
  have edge : readLE out (r 2 - 792#64) 8 = b + BitVec.ofNat 64 cap := by rv_fact
  have script : readLE out (r 2 - 476#64) 4 = BitVec.ofNat 64 (bytes.length + 1) := by rv_fact
  have first : readLE out (r 2 - 504#64) 1 = BitVec.ofNat 64 bytes.length := by rv_fact
  have held := held.stack whole stores (by
    simpa using partD.trans (show Part (r 2 - 504#64, 32) (room r) by region)) still
  have object : TempScript p H (r 2 - 504#64) (UInt8.ofNat bytes.length :: bytes) (r 2 - 504#64)
      out := by
    refine height_text (by region) few ?_ first ?_
    · rw [show r 2 - 504#64 + 28#64 = r 2 - 476#64 from by bv_omega]
      exact script
    · rwa [show r 2 - 504#64 + 1#64 = r 2 - 503#64 from by bv_omega]
  refine next w out (host.frozen still) (code.frozen still) held edge object ?_ ?_ ?_ ?_
  · exact (kept' 2 (by decide)).trans u2
  · exact (kept' 24 (by decide)).trans u24
  · exact (kept' 26 (by decide)).trans u26
  · exact fun k mem => (kept' k (by revert k; decide)).trans (kept k mem)

set_option maxRecDepth 65536 in
/-- The function frees the block with the bytes of the height. -/
theorem dropBytes (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488) (cover : lib.Covers (heapLibrary H))
    {script : List UInt8} (short : script.length ≤ 28) (host : Host p lib cell heap)
    (code : Linked p CoreBlockRV64.image heap)
    (held : HeldBlock p H (room r) m spent bytes b cap heap)
    (edge : readLE heap (r 2 - 792#64) 8 = b + BitVec.ofNat 64 cap)
    (text : TempScript p H (r 2 - 504#64) script (r 2 - 504#64) heap)
    (u2 : u 2 = r 2 - 800#64) (u24 : u 24 = r 2 - 504#64) (u26 : u 26 = b)
    (kept : Keeps steady u v)
    (next : ∀ u heap, Expected p lib H cell r v m spent script u heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 472#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 1578#64, u, heap⟩ post := by
  have code' := code .contextualCheckBlock
  have ⟨guard, guardFixed⟩ := And.intro host.guard host.guardFixed
  have old : Later p heap heap := .refl
  have still := host.keep
  have live := held.live
  have nonzero := held.nonzero
  have small : cap < 2 ^ 64 := by have := held.small; unfold largeLimit at this; omega
  rv_run code'
  rw [ite_eq_right nonzero]
  rv_run code'
  rw [add_sub_cancel_word]
  rv_heap (leads_delete (n := cap) cover) with q out same keeps release
  have deep : r 2 - 800#64 - 4096#64 = r 2 - 4896#64 := by rw [BitVec.sub_sub]; rfl
  rw [deep] at keeps
  have release : H.Release [(r 2 - 800#64 - 4096#64, 4096)] heap out b cap := release
  rw [deep] at release
  have taken := held.since.owned (taken_part stackTaken (show Part (r 2 - 504#64, 32) _ by region))
  have gap := held.fresh.apart stackTaken
  have frame : Copy heap out (r 2 - 504#64) (r 2 - 504#64) 32 := by
    refine keeps_copy keeps taken ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by region, by region⟩
  have code' := code .contextualCheckBlock
  have low : Part (r 2 - 4896#64, 4096) (room r) := by region
  rv_run code' 472
  refine next q out ⟨host, code, text.copied short frame, short,
    held.since.trans (d := 0) (Since.release release) (by simpa using ⟨held.some, held.fresh⟩)
      (by simpa using .inl low), held.same.trans old, ?_, ?_, ?_⟩
  case refine_3 => rv_keeps
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
