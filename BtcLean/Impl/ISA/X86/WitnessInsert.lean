import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.HeapScriptSnoc
import BtcLean.Impl.ISA.X86.WitnessInsertCode
import BtcLean.Impl.ISA.X86.WitnessProgramCall

/-!
  # Appending one byte to the script of a key hash on x86-64

  The insertion works below the frame of VerifyWitnessProgram, so its
  stack belongs to that frame.

  Checked claims:
  * The script object at offset 112 ends with the new byte.
  * The local variables and the caller's registers stay as they are.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs back sp q : Word}
  {rest mine blocks : List (Word × Nat)} {k : Nat} {vals : List (Word × Nat × Word)}
  {g : Nat → Word} {u : State} {post : State → Prop} {bytes : List UInt8} {b : UInt8}

/-- The variables of the caller are neither below its stack pointer nor in
the script object. -/
def InsertClear (vals : List (Word × Nat × Word)) : Prop :=
  ∀ z ∈ cellSlots vals, SlotsApart (18446744073709483808#64, 67808) z ∧
    SlotsApart (112#64, 32) z ∧ (z.1 + 67808#64).toNat + z.2 ≤ 67808 + 744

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

/-- One byte that waits at `q` is appended to the object at offset 112. -/
theorem appendLocal (h : FrameState H S base start programShape sp rest mine k u.mem vals blocks)
    (fixed : FrameFixed p H lib S base fs programShape sp rest) (code : Linked p base)
    (call : Calling sp fs g m insertEntry back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (script : HeapScript u.mem (sp + 112#64) (sp + 112#64) 0 bytes)
    (short : bytes.length < 28) (dst : u.regs 7 = sp + 112#64)
    (at_ : u.regs 6 = sp + 112#64 + word bytes.length) (from_ : u.regs 2 = sp + q)
    (byte : u.mem (sp + q) = b.toBitVec) (place : q ∈ [(108 : Word), 109, 110, 111])
    (clear : InsertClear vals)
    (next : ∀ v, CallSite sp fs g back v →
      HeapScript v.mem (sp + 112#64) (sp + 112#64) 0 (bytes ++ [b]) →
      FrameState H S base start programShape sp rest mine k v.mem vals blocks →
      Served p lib post v) :
    Served p lib post u := by
  have room : StackRoom p 67808 744 0 sp := fixed.room
  have fits : programShape.Fits (cellSlots vals) := fun z mem => (clear z mem).2.2
  have away := fixed.frame.guard fixed.ses
  have object : UserSpan p.writable (sp + 112#64) 32 := room.store _ 32 (by decide)
  have access : UserSpan p.readable (sp + 112#64) 32 := room.load _ 32 (by decide)
  have link := call.link
  have top := call.top
  rw [linkSlot_eq] at top
  rw [top] at link
  have field : readLE u.mem (sp + 112#64 + 28#64) 4 = word bytes.length := script.field
  have linked := code.work fixed.ses h.work
  have canary := fixed.ses.canary h.work
  have low {os : List (Word × Nat)} (inside : ∀ o ∈ os, 0 < o.2 ∧
      (o.1 - 18446744073709483808#64).toNat + o.2 ≤ 67808) :
      ∀ o ∈ os, ∀ z ∈ cellSlots vals, SlotsApart o z := fun o mem z mem' =>
    within (clear z mem').1 (inside o mem)
  have objectGap : DisjointRead (sp - BitVec.ofNat 64 67808) 67808 (sp + 112#64 + 28#64) 4 := by
    have := spots_apart (sp := sp) (os := [(18446744073709483808#64, 67808)])
      (zs := [(140#64, 4)]) (by decide) _ (List.mem_singleton_self _) _
      (List.mem_singleton_self _)
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact this.reads
  obtain ⟨pc, r, f, m1, fsV⟩ := u
  obtain ⟨rfl, rfl, -, -, kept⟩ := call
  dsimp only at *
  obtain ⟨-, t, path, heap, call, count, r5, r14, r12, keep, cells⟩ := insertBegin (f := f)
    (fs := fsV) linked room top fixed.ses.tls away canary link dst at_ from_
    (access.field 28 4 (by decide)) objectGap field short
  have h1 := h.store (rs := []) (os := [(18446744073709551544#64, 64)]) fixed keep (by simp)
    (by decide) (low (by decide)) fits
  -- the saved registers join the variables
  have h2 : FrameState H S base start programShape sp rest mine k heap
      (insertCells r (readLE base (fsV + 40#64) 8) back ++ vals) blocks :=
    { h1 with cells := List.forall_mem_append.mpr ⟨cells, h1.cells⟩ }
  have save : ∀ o ∈ [((18446744073709483808#64 : Word), 67728), (112#64, 32)],
      ∀ z ∈ cellSlots (insertCells r (readLE base (fsV + 40#64) 8) back ++ vals),
        SlotsApart o z := by
    intro o mem z mem'
    rw [cellSlots, List.map_append, List.mem_append] at mem'
    rcases mem' with mem' | mem'
    · have fixed : ∀ o ∈ [((18446744073709483808#64 : Word), 67728), (112#64, 32)],
          ∀ z ∈ cellSlots (insertCells r (readLE base (fsV + 40#64) 8) back), SlotsApart o z := by
        simp only [insertCells, cellSlots, List.map_cons, List.map_nil]
        decide
      exact fixed o mem z mem'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact within (clear z mem').1 (by decide)
      · exact (clear z mem').2.1
  have fits' : programShape.Fits
      (cellSlots (insertCells r (readLE base (fsV + 40#64) 8) back ++ vals)) := by
    intro z mem
    rw [cellSlots, List.map_append, List.mem_append] at mem
    rcases mem with mem | mem
    · have fixed : programShape.Fits
          (cellSlots (insertCells r (readLE base (fsV + 40#64) 8) back)) := by
        simp only [insertCells, cellSlots, List.map_cons, List.map_nil]
        decide
      exact fixed z mem
    · exact fits z mem
  -- memmove has nothing to move
  have at0 : sp = sp + 18446744073709551520#64 + 96#64 := by
    rw [BitVec.add_assoc]
    exact (BitVec.add_zero sp).symm
  have inner : StackFrame S 4104 96 (sp + 18446744073709551520#64) :=
    fixed.frame.callee (taken := 96) at0 (by decide) (by decide) (by decide)
  have link3 : Changes (spots sp [(18446744073709551512#64, 8)]) heap t.mem := by
    rw [call.mem, linkSlot_eq, BitVec.add_assoc]
    exact StackReads.spot .refl _ (by decide)
  have h3 := h2.store (rs := []) (os := [(18446744073709551512#64, 8)]) fixed link3 (by simp)
    (by decide) (fun o mem z mem' => within (save _ List.mem_cons_self z mem') (by
      obtain rfl := List.mem_singleton.mp mem
      decide)) fits'
  refine .code path (slide fixed.ses inner (by decide) (by decide) call (path.direction.trans df)
    (by decide) h3.work .start (rs := [callRange (sp + 18446744073709551520#64)])
    ⟨_, List.mem_singleton_self _, .refl⟩ count fun v site moved _ work trail => ?_)
  have range : callRange (sp + 18446744073709551520#64) =
      (sp + 18446744073709547416#64, 4096) := by
    rw [callRange, BitVec.add_assoc]
    rfl
  rw [range] at moved trail
  have h4 := h3.callee (rs := []) (os := [(18446744073709547416#64, 4096)]) fixed trail work
    (by simp) (by decide) (fun o mem z mem' => within (save _ List.mem_cons_self z mem') (by
      obtain rfl := List.mem_singleton.mp mem
      decide)) fits'
  -- nothing but the stack below the frame has changed
  have c4 : Changes (spots sp [(18446744073709483808#64, 67800)]) m1 v.mem :=
    (StackBlock.spots_cover keep (by decide)).trans ((StackBlock.spots_cover link3
      (by decide)).trans (StackBlock.spots_cover (os := [(18446744073709547416#64, 4096)]) moved
        (by decide)))
  have script4 : HeapScript v.mem (sp + 112#64) (sp + 112#64) 0 bytes := by
    have gap := spots_apart (sp := sp) (os := [(18446744073709483808#64, 67800)])
      (zs := [(112#64, 32)]) (by decide)
    exact script.after c4 (fun q mem => (gap q mem _ (List.mem_singleton_self _)).reads)
      fun q mem => (gap q mem _ (List.mem_singleton_self _)).heads le_rfl (by omega)
  have waits : SlotsApart (18446744073709483808#64, 67800) (q, 1) ∧ SlotsApart (140#64, 4) (q, 1) ∧
      (q + BitVec.ofNat 64 67808).toNat + 1 ≤ 67808 + 744 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at place
    rcases place with rfl | rfl | rfl | rfl <;> decide
  have byte4 : v.mem (sp + q) = b.toBitVec := by
    refine (c4 _ (outside_iff.mpr fun r mem hit => ?_)).trans byte
    obtain rfl := List.mem_singleton.mp mem
    exact SlotsApart.spots (sp := sp) waits.1 _ hit (by simp [Hits])
  have kept4 := calleeSaved_all.mp site.kept
  have field4 : readLE v.mem (sp + 112#64 + 28#64) 4 = word bytes.length := script4.field
  have df4 := site.direction
  obtain ⟨pc4, r4, f4, m4, fs4⟩ := v
  obtain ⟨pc, top4, -, tls4, -⟩ := site
  dsimp only at *
  subst pc tls4
  obtain ⟨-, w, path, pcW, tlsW, topW, x, value, memW⟩ := insertByte (f := f4) (fs := fs4)
    (code.work fixed.ses h4.work) (kept4.2.1.trans r5) (kept4.2.2.2.2.1.trans r14)
    (kept4.2.2.1.trans r12) object access (room.load q 1 waits.2.2)
    (object.field bytes.length 1 (by omega)) field4 (by omega)
  refine .code path ?_
  have value : x.truncate 8 = b.toBitVec := by
    refine value.trans ((storeLE_changes (sp + q) (outside_iff.mpr fun r mem hit => ?_)).trans
      byte4)
    obtain rfl := List.mem_singleton.mp mem
    rw [BitVec.add_assoc] at hit
    exact SlotsApart.spots (sp := sp) (r := (140#64, 4)) waits.2.1 _ hit (by simp [Hits])
  have memW : w.mem = snocMemory m4 (sp + 112#64) (sp + 112#64) x 0 bytes.length := memW
  have script5 : HeapScript w.mem (sp + 112#64) (sp + 112#64) 0 (bytes ++ [b]) :=
    memW ▸ script4.snoc (.inl ⟨rfl, by omega⟩) (by simp) value
  have c5 : Changes (spots sp [(112#64, 32)]) m4 w.mem := by
    refine (memW ▸ snocMemory_changes m4 (sp + 112#64) (sp + 112#64) x 0 bytes.length).parts
      fun r mem => ⟨(sp + 112#64, 32), by simp [spots], ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact .refl
    · refine .at_ (s := (sp + 112#64, 32)) _ 1 ?_
      rw [Counts.value (by omega)]
      dsimp only
      omega
  have h5 := h4.store (rs := []) (os := [(112#64, 32)]) fixed c5 (by simp) (by decide)
    (fun o mem z mem' => save o (List.mem_cons_of_mem _ mem) z mem') fits'
  have dfW := path.direction.trans df4
  obtain ⟨pc5, r5, f5, m5, fs5⟩ := w
  dsimp only at *
  subst pcW tlsW
  obtain ⟨-, x, path, pcX, topX, keptX, tlsX, memX⟩ := insertEnd (f := f5) (fs := fs5) (g := r)
    (code.work fixed.ses h5.work) room (topW.trans top4) fixed.ses.tls
    (fixed.ses.canary h5.work) (fun v mem => h5.cells v (List.mem_append_left _ mem)) user
  exact .code path (next x ⟨pcX, topX, fun j mem => (keptX j mem).trans (kept j mem), tlsX,
    path.direction.trans dfW⟩ (memX ▸ script5)
    (memX ▸ h5.forget fun v mem => List.mem_append_right _ mem))

end BtcLean.Impl.ISA.X86.Witness
