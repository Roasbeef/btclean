import BtcLean.Impl.ISA.X86.InterpreterCopyCode
import BtcLean.Impl.ISA.X86.InterpreterDrafted
import BtcLean.Impl.ISA.X86.InterpreterDupCopy

/-!
  # The copy of one element on x86-64

  Checked claims:
  * `Loaded.copy`: the code that copies one element fills a new block with
    its contents and starts the new header. This holds for each use of the
    inlined copy constructor, for a source on the stack or in the frame and
    for a target in the frame or on the stack.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m0 : Memory} {fs old out a t src D w c : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap hold got back done reg : Nat}
  {last bytes : List UInt8} {rows : List StackRow} {vs : List Spare}
  {g : Nat → Word} {g' : Word → Nat → Word} {cx : Word → State → Prop}
  {u : State} {post : State → Prop}

/-- What follows a copy. The word `c` with the opcode is still in the frame. -/
def CopyDone (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall)
    (mine : List (Word × Nat)) (k n : Nat) (old : Word) (room : Nat) (last : List UInt8)
    (out : Word) (cap : Nat) (rows : List StackRow) (vs : List Spare) (D : Word)
    (bytes : List UInt8) (g' : Word → Nat → Word) (done : Nat) (cx : Word → State → Prop)
    (c : Word) : Prop :=
  ∀ v t, Drafted H S base start E mine k v.mem n old room last out cap rows vs D t bytes →
    Reached fs E.sp (g' t) done v.mem v → cx t v → v.directionFlag = false →
    readLE v.mem (E.sp + 180#64) 4 = c → Served p lib post v

/-- The block is there, and the copy starts. -/
private theorem Loaded.held (fixed : EvalFixed p H lib S base start fs E)
    (h : Loaded H S base start E mine k u.mem n old room last out cap rows vs
      (scriptBlocks t bytes.length))
    (s : Source E out rows vs src a bytes) (target : Target E out cap rows vs D)
    (short : bytes.length ≤ 520) (spill : readLE u.mem (E.sp + 56#64) 8 = w)
    (holdC : HoldCode p fs E.sp E.vec out rows.length cap src a D w bytes.length g hold back
      done g' cx reg)
    (backC : 1 < bytes.length → BackCode p fs E.sp E.vec out rows.length cap g' back done cx)
    (user : (evalEntry + BitVec.ofNat 64 back).toNat < 2 ^ 47)
    (site : Reached fs E.sp g hold u.mem u) (block : u.regs reg = t)
    (null : bytes.length = 0 ↔ t = 0) (df : u.directionFlag = false)
    (cell : readLE u.mem (E.sp + 180#64) 4 = c)
    (next : CopyDone p H lib post S base start fs E mine k n old room last out cap rows vs D bytes
      g' done cx c) : Served p lib post u := by
  have body := h.stage.body fixed
  obtain ⟨begin_, end_, -, access⟩ := h.source fixed s short
  have mine_ (some : bytes.length ≠ 0) : (t, bytes.length) ∈ scriptBlocks t bytes.length := by
    simp [blocks_some some]
  have into (some : bytes.length ≠ 0) : UserSpan p.writable t bytes.length :=
    fixed.ses.writable h.stage.work (r := (t, bytes.length)) ⟨_, List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (mine_ some))))), .refl⟩ (by dsimp only; omega)
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcU, tlsU, topU, keptU, -⟩ := site
  dsimp only at *
  subst pcU tlsU
  obtain ⟨-, v, path, heap, keep, first, stop, rest⟩ := holdC (f := f) body topU keptU block
    spill begin_ end_ (fun some => by simpa using (access some).1.field 0 1 (by omega))
    (fun some => by simpa using (into some).field 0 1 (by omega))
  refine .code path ?_
  have dfV := path.direction.trans df
  have h1 := h.target fixed target (keep.mono (by simp))
  have cell1 := (h.targetCell fixed target keep (by simp)).trans cell
  have data := (h1.source fixed s short).2.2.1
  by_cases few : bytes.length ≤ 1
  · rw [ite_eq_left few] at rest
    obtain ⟨site, r1⟩ := rest
    refine next v t ?_ ⟨site.pc, site.tls, site.top, site.kept, rfl⟩ r1 dfV
      ?_
    all_goals rw [site.mem]
    rotate_left
    · by_cases none : bytes.length = 0
      · rw [ite_eq_left none, cell1]
      · rw [ite_eq_right none]
        have one : bytes.length = 1 := by omega
        have byte : Changes [(t, bytes.length)] heap (storeLE 1 heap t (readLE heap a 1)) := by
          simpa using Changes.store (rs := [(t, bytes.length)]) (off := 0) List.mem_cons_self
            (by omega) (by simp) heap (readLE heap a 1)
        exact (h1.targetCell fixed target byte (by simp [mine_ none])).trans cell1
    by_cases none : bytes.length = 0
    · rw [ite_eq_left none]
      have nil := List.length_eq_zero_iff.mp none
      exact ⟨h1, first, stop, null, by simp [nil, ShaReply.argument, word], short⟩
    · rw [ite_eq_right none]
      have one : bytes.length = 1 := by omega
      have byte : Changes [(t, bytes.length)] heap (storeLE 1 heap t (readLE heap a 1)) := by
        simpa using Changes.store (rs := [(t, bytes.length)]) (off := 0) List.mem_cons_self
          (by omega) (by simp) heap (readLE heap a 1)
      have inside : ∀ r ∈ [(t, bytes.length)], r ∈ spots E.sp callSlots ∨
          r ∈ scriptBlocks t bytes.length := by simp [mine_ none]
      have keep0 := h1.targetRead fixed target byte inside 0#64 8 (by decide)
      have keep16 := h1.targetRead fixed target byte inside 16#64 8 (by decide)
      rw [BitVec.add_zero] at keep0
      refine ⟨?_, keep0.trans first, keep16.trans stop, null, copied_byte one data, short⟩
      rw [blocks_some none] at h1 ⊢
      exact h1.fill fixed (byte.mono (by simp))
  rw [ite_eq_right few] at rest
  obtain ⟨call, dst, from_, count⟩ := rest
  have none : bytes.length ≠ 0 := by omega
  have link : Changes (spots E.sp callSlots) heap v.mem := (link_changes call).parts
    (List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, .offsets (by decide)⟩)
  have h2 := h1.calls fixed link
  have data2 := (h2.source fixed s short).2.2.1
  obtain ⟨read, away⟩ := (h2.source fixed s short).2.2.2 none
  have at2 := h2.stage
  rw [blocks_some none] at at2
  refine at2.copy fixed call dfV user (by omega) dst from_ count read away
    fun z siteZ block' keepZ dataZ _ => ?_
  have wide : Changes ((t, bytes.length) :: spots E.sp callSlots) v.mem z.mem :=
    keepZ.parts (List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self, .refl⟩,
      List.forall_mem_singleton.mpr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
        .head (by decide)⟩⟩)
  have field (o : Word) (fit : o.toNat + 8 ≤ 24) :
      readLE z.mem (D + o) 8 = readLE heap (D + o) 8 :=
    (h2.targetRead fixed target wide (List.forall_mem_cons.mpr ⟨.inr (mine_ none),
      fun r mem => .inl mem⟩) o 8 fit).trans
      (h1.targetRead fixed target link (fun r mem => .inl mem) o 8 fit)
  have keep0 := field 0#64 (by decide)
  have keep16 := field 16#64 (by decide)
  rw [BitVec.add_zero] at keep0
  have h3 : Loaded H S base start E mine k z.mem n old room last out cap rows vs
      (scriptBlocks t bytes.length) := by
    rw [blocks_some none] at h2 ⊢
    exact h2.fill fixed wide
  have bodyZ := h3.stage.body fixed
  have cellZ : readLE z.mem (E.sp + 180#64) 4 = c := ((h2.targetCell fixed target wide
    (List.forall_mem_cons.mpr ⟨.inr (.inr (mine_ none)), fun r mem => .inr (.inl mem)⟩)).trans
      (h1.targetCell fixed target link fun r mem => .inr (.inl mem))).trans cell1
  have filled : Drafted H S base start E mine k z.mem n old room last out cap rows vs D t bytes :=
    ⟨h3, keep0.trans first, keep16.trans stop, null, dataZ.trans data2, short⟩
  obtain ⟨pcZ, rZ, fZ, mZ, fsZ⟩ := z
  obtain ⟨pcE, topZ, keptZ, tlsZ, dfZ⟩ := siteZ
  dsimp only at *
  subst pcE tlsZ
  obtain ⟨-, x, pathX, siteX, r1⟩ := backC (by omega) (f := fZ) bodyZ topZ keptZ block'
  refine .code pathX (next x t (siteX.mem.symm ▸ filled) ⟨siteX.pc, siteX.tls, siteX.top,
    siteX.kept, rfl⟩ r1 (pathX.direction.trans dfZ)
    (siteX.mem.symm ▸ cellZ))

/-- One element is copied. The new header still misses the end of the
contents. -/
theorem Loaded.copy (fixed : EvalFixed p H lib S base start fs E)
    (h : Loaded H S base start E mine (k + 1) u.mem n old room last out cap rows vs [])
    (s : Source E out rows vs src a bytes) (target : Target E out cap rows vs D)
    (short : bytes.length ≤ 520) (spill : readLE u.mem (E.sp + 56#64) 8 = w)
    (gotC : GotCode p got hold reg)
    (holdC : HoldCode p fs E.sp E.vec out rows.length cap src a D w bytes.length g hold back
      done g' cx reg)
    (backC : 1 < bytes.length → BackCode p fs E.sp E.vec out rows.length cap g' back done cx)
    (user : (evalEntry + BitVec.ofNat 64 got).toNat < 2 ^ 47 ∧
      (evalEntry + BitVec.ofNat 64 back).toNat < 2 ^ 47)
    (req : Requested fs E.sp g hold got bytes.length m0 u reg) (df : u.directionFlag = false)
    (cell : readLE u.mem (E.sp + 180#64) 4 = c)
    (next : CopyDone p H lib post S base start fs E mine k n old room last out cap rows vs D bytes
      g' done cx c) : Served p lib post u := by
  by_cases none : bytes.length = 0
  · rw [Requested, ite_eq_left none] at req
    obtain ⟨site, block⟩ := req
    refine Loaded.held (t := 0) fixed ?_ s target short spill holdC backC user.2
      ⟨site.pc, site.tls, site.top, site.kept, rfl⟩ block (by simp [none]) df cell next
    rw [none, scriptBlocks_none]
    exact h.fewer
  · rw [Requested, ite_eq_right none] at req
    obtain ⟨call, count⟩ := req
    refine h.create fixed call df user.1 count (by omega) (by unfold heapLimit; omega)
      fun v site nonnull same h1 => ?_
    have linked := fixed.linked.work fixed.ses h1.stage.work
    obtain ⟨pcV, rV, fV, mV, fsV⟩ := v
    obtain ⟨pcE, topV, keptV, tlsV, dfV⟩ := site
    dsimp only at *
    subst pcE tlsV
    obtain ⟨-, x, path, site, r1⟩ := gotC (f := fV) (fs := fsV) linked topV keptV
    refine .code path (Loaded.held (t := rV 0) fixed ?_ s target short ?_ holdC backC user.2
      ⟨site.pc, site.tls, site.top, site.kept, rfl⟩ r1 ⟨fun eq => absurd eq none,
        fun eq => absurd eq nonnull⟩ (path.direction.trans dfV) ?_ next)
    · rw [site.mem, blocks_some none]
      exact h1
    · rw [site.mem]
      exact (same 56#64 8 (by decide) (by decide)).trans spill
    · rw [site.mem]
      exact (same 180#64 4 (by decide) (by decide)).trans cell

end BtcLean.Impl.ISA.X86.Interpreter
