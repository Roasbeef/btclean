import BtcLean.Impl.ISA.HeapScriptSnoc
import BtcLean.Impl.ISA.RV64.CoreFrameState
import BtcLean.Impl.ISA.RV64.CoreWitnessInsertCode

/-!
  # Appending one byte to the script of a key hash on RV64

  The insertion works below the frame of VerifyWitnessProgram, so its
  stack belongs to that frame.

  Checked claims:
  * The script object at offset 152 ends with the new byte.
  * The local variables and the caller's registers stay as they are.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend hiding Linked
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell back sp q : Word}
  {rest mine blocks : List (Word × Nat)} {k : Nat} {vals : List (Word × Nat × Word)}
  {g : Nat → Word} {u : State} {post : State → Prop} {bytes : List UInt8} {b : UInt8}

/-- The variables of the caller are neither below its stack pointer nor in
the script object. -/
def InsertClear (vals : List (Word × Nat × Word)) : Prop :=
  ∀ z ∈ cellSlots vals, SlotsApart (18446744073709483920#64, 67696) z ∧
    SlotsApart (152#64, 32) z ∧ (z.1 + 67696#64).toNat + z.2 ≤ 67696 + 800

/-- A slot inside another one keeps the distance. -/
private theorem within {o r z : Word × Nat} (h : SlotsApart r z)
    (inside : 0 < o.2 ∧ (o.1 - r.1).toNat + o.2 ≤ r.2) : SlotsApart o z := by
  obtain ⟨pos, inside⟩ := inside
  obtain ⟨h1, h2⟩ := h
  have e1 : z.1 - o.1 = z.1 - r.1 - (o.1 - r.1) := by grind
  have e2 : o.1 - z.1 = o.1 - r.1 - (z.1 - r.1) := by grind
  have e3 : r.1 - z.1 = -(z.1 - r.1) := by grind
  rw [e3] at h2
  rw [SlotsApart, e1, e2]
  generalize z.1 - r.1 = x at *
  generalize o.1 - r.1 = y at *
  rw [BitVec.toNat_neg] at h2
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  by_cases none : x.toNat = 0 <;> omega

/-- One byte that waits at `q` is appended to the object at offset 152. -/
theorem appendLocal (h : FrameState H S base start programShape sp rest mine k u.mem vals blocks)
    (fixed : FrameFixed p H lib S base cell programShape sp rest) (code : Linked p base)
    (call : Calling sp g m insertEntry back u) (even : back.toNat % 2 = 0)
    (script : HeapScript u.mem (sp + 152#64) (sp + 152#64) 0 bytes)
    (short : bytes.length < 28) (dst : u.regs 10 = sp + 152#64)
    (at_ : u.regs 11 = sp + 152#64 + word bytes.length) (from_ : u.regs 12 = sp + q)
    (byte : u.mem (sp + q) = b.toBitVec) (place : q ∈ [(52 : Word), 53, 54, 55])
    (clear : InsertClear vals)
    (next : ∀ v, CallSite sp g back v →
      HeapScript v.mem (sp + 152#64) (sp + 152#64) 0 (bytes ++ [b]) →
      FrameState H S base start programShape sp rest mine k v.mem vals blocks →
      Served p lib post v) :
    Served p lib post u := by
  have room : Room p 67696 800 0 sp := fixed.room
  have fits : programShape.Fits (cellSlots vals) := fun z mem => (clear z mem).2.2
  have seen := fixed.frame.seen fixed.ses h.work
  have field : readLE u.mem (sp + 180#64) 4 = word bytes.length := by
    have := script.field
    rwa [BitVec.add_assoc] at this
  have linked := code.work fixed.ses h.work
  have low {os : List (Word × Nat)} (inside : ∀ o ∈ os, 0 < o.2 ∧
      (o.1 - 18446744073709483920#64).toNat + o.2 ≤ 67696) :
      ∀ o ∈ os, ∀ z ∈ cellSlots vals, SlotsApart o z := fun o mem z mem' =>
    within (clear z mem').1 (inside o mem)
  obtain ⟨pc, r, m1⟩ := u
  obtain ⟨rfl, rfl, link, top, kept⟩ := call
  dsimp only at *
  obtain ⟨t, path, pcT, linkT, count, regs, keep, cells⟩ := insertBegin linked room top kept link
    seen dst at_ from_ field short
  have h1 := h.store (rs := []) (os := [(18446744073709551544#64, 72)]) fixed keep (by simp)
    (by decide) (low (by decide)) fits
  -- the saved registers join the variables
  have h2 : FrameState H S base start programShape sp rest mine k t.mem
      (insertCells g (readLE base cell 8) back ++ vals) blocks :=
    { h1 with cells := List.forall_mem_append.mpr ⟨cells, h1.cells⟩ }
  have save : ∀ o ∈ [((18446744073709483920#64 : Word), 67624), (152#64, 32)],
      ∀ z ∈ cellSlots (insertCells g (readLE base cell 8) back ++ vals), SlotsApart o z := by
    intro o mem z mem'
    rw [cellSlots, List.map_append, List.mem_append] at mem'
    rcases mem' with mem' | mem'
    · have fixed : ∀ o ∈ [((18446744073709483920#64 : Word), 67624), (152#64, 32)],
          ∀ z ∈ cellSlots (insertCells g (readLE base cell 8) back), SlotsApart o z := by
        simp only [insertCells, cellSlots, List.map_cons, List.map_nil]
        decide
      exact fixed o mem z mem'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact within (clear z mem').1 (by decide)
      · exact (clear z mem').2.1
  have fits' : programShape.Fits
      (cellSlots (insertCells g (readLE base cell 8) back ++ vals)) := by
    intro z mem
    rw [cellSlots, List.map_append, List.mem_append] at mem
    rcases mem with mem | mem
    · have fixed : programShape.Fits
          (cellSlots (insertCells g (readLE base cell 8) back)) := by
        simp only [insertCells, cellSlots, List.map_cons, List.map_nil]
        decide
      exact fixed z mem
    · exact fits z mem
  -- memmove has nothing to move
  have at0 : sp = sp + 18446744073709551536#64 + 80#64 := by
    rw [BitVec.add_assoc]
    exact (BitVec.add_zero sp).symm
  have inner : StackFrame S 4096 80 (sp + 18446744073709551536#64) :=
    fixed.frame.callee (taken := 80) at0 (by decide) (by decide) (by decide)
  have call : Calling (sp + 18446744073709551536#64) t.regs t.mem (HeapService.move).base
      (insertEntry + 110) t := ⟨pcT, rfl, linkT, (insertRegs_all regs).1, fun _ _ => rfl⟩
  refine .code path (slide fixed.ses inner (by decide) call (by decide) h2.work .start
    (rs := [callRange (sp + 18446744073709551536#64)]) ⟨_, List.mem_singleton_self _, .refl⟩ count
    fun v site moved _ work trail => ?_)
  have range : callRange (sp + 18446744073709551536#64) =
      (sp + 18446744073709547440#64, 4096) := by
    rw [callRange, BitVec.add_assoc]
    rfl
  rw [range] at moved trail
  have h4 := h2.callee (rs := []) (os := [(18446744073709547440#64, 4096)]) fixed trail work
    (by simp) (by decide) (fun o mem z mem' => within (save _ List.mem_cons_self z mem') (by
      obtain rfl := List.mem_singleton.mp mem
      decide)) fits'
  -- nothing but the stack below the frame has changed
  have c4 : Changes (spots sp [(18446744073709483920#64, 67696)]) m1 v.mem :=
    (StackBlock.spots_cover keep (by decide)).trans
      (StackBlock.spots_cover (os := [(18446744073709547440#64, 4096)]) moved (by decide))
  have script4 : HeapScript v.mem (sp + 152#64) (sp + 152#64) 0 bytes := by
    have gap := spots_apart (sp := sp) (os := [(18446744073709483920#64, 67696)])
      (zs := [(152#64, 32)]) (by decide)
    exact script.after c4 (fun q mem => (gap q mem _ (List.mem_singleton_self _)).reads)
      fun q mem => (gap q mem _ (List.mem_singleton_self _)).heads le_rfl (by omega)
  have waits : SlotsApart (18446744073709483920#64, 67696) (q, 1) ∧ SlotsApart (180#64, 4) (q, 1) ∧
      (q + BitVec.ofNat 64 67696).toNat + 1 ≤ 67696 + 800 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at place
    rcases place with rfl | rfl | rfl | rfl <;> decide
  have byte4 : v.mem (sp + q) = b.toBitVec := by
    refine (c4 _ (outside_iff.mpr fun r mem hit => ?_)).trans byte
    obtain rfl := List.mem_singleton.mp mem
    exact SlotsApart.spots (sp := sp) waits.1 _ hit (by simp [Hits])
  have field4 : readLE v.mem (sp + 180#64) 4 = word bytes.length := by
    have := script4.field
    rwa [BitVec.add_assoc] at this
  have regs4 := returnRegs regs site (by simp [insertRegs, CoreSha.saved])
  obtain ⟨pc4, r4, m4⟩ := v
  obtain ⟨pc, -, -⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨w, path, pcW, regsW, x, value, memW⟩ := insertByte (code.work fixed.ses h4.work) room
    regs4 (room.span q 1 waits.2.2) ((room.own 152#64 32 (by decide)).field bytes.length 1
      (by omega)) field4 (by omega)
  refine .code path ?_
  have value : x.truncate 8 = b.toBitVec := by
    refine value.trans ((storeLE_changes (sp + q) (outside_iff.mpr fun r mem hit => ?_)).trans
      byte4)
    obtain rfl := List.mem_singleton.mp mem
    exact SlotsApart.spots (sp := sp) (r := (180#64, 4)) waits.2.1 _ hit (by simp [Hits])
  have memW : w.mem = snocMemory m4 (sp + 152#64) (sp + 152#64) x 0 bytes.length := by
    rw [memW, snocMemory, show sp + 152#64 + 28#64 = sp + 180#64 by
      rw [BitVec.add_assoc]
      rfl]
    rfl
  have script5 : HeapScript w.mem (sp + 152#64) (sp + 152#64) 0 (bytes ++ [b]) :=
    memW ▸ script4.snoc (.inl ⟨rfl, by omega⟩) (by simp) value
  have c5 : Changes (spots sp [(152#64, 32)]) m4 w.mem := by
    refine (memW ▸ snocMemory_changes m4 (sp + 152#64) (sp + 152#64) x 0 bytes.length).parts
      fun r mem => ⟨(sp + 152#64, 32), by simp [spots], ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .refl
    · refine .at_ (s := (sp + 152#64, 32)) _ 1 ?_
      rw [X86.Counts.value (by omega)]
      dsimp only
      omega
  have h5 := h4.store (rs := []) (os := [(152#64, 32)]) fixed c5 (by simp) (by decide)
    (fun o mem z mem' => save o (List.mem_cons_of_mem _ mem) z mem') fits'
  obtain ⟨pc5, r5, m5⟩ := w
  dsimp only at *
  subst pcW
  obtain ⟨x, path, site, memX⟩ := insertEnd (g := g) (code.work fixed.ses h5.work) room regsW
    (fixed.frame.seen fixed.ses h5.work) (fun v mem => h5.cells v (List.mem_append_left _ mem))
    even
  exact .code path (next x site (memX ▸ script5)
    (memX ▸ h5.forget fun v mem => List.mem_append_right _ mem))

end BtcLean.Impl.ISA.RV64.CoreWitness
