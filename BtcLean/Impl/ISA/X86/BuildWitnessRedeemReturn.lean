import BtcLean.Impl.ISA.X86.BuildWitnessCheck
import BtcLean.Impl.ISA.X86.BuildWitnessRedeemKept
import BtcLean.Impl.ISA.X86.BuildWitnessRedeemMethods

/-!
  # btcd's buildWitnessProgram finds no program in a P2SH input on x86-64

  The input script has only pushes, the redeem script is no witness program, and
  the witness is empty.

  Checked claims:
  * For every witness, the helper finds the last push of the input script.
  * Without a program, it returns a nil error and leaves the engine unchanged.
  * It writes only to 457 bytes of the stack.
-/

namespace BtcLean.Impl.ISA.X86.BuildWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (LiveTables word)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m heap out : Memory}
  {sp vm data ptr cap ra bp g fs w : Word} {bytes sig : List UInt8} {s : State}

/-- The state in the helper when it starts its next step at `off`. Since the
memory `m`, only the lower part of the stack area has changed. -/
structure At (off : Word) (m : Memory) (sp vm ptr cap bp ra g fs : Word) (sig : List UInt8)
    (s : State) (w : Word := 0) : Prop where
  /-- The position. -/
  pc : s.pc = btcdAMD64BuildWitnessProgramBase + off
  /-- The registers. -/
  regs : s.regs 4 = frame sp + 8 ∧ s.regs 14 = g ∧ s.fsBase = fs ∧ s.regs 46 = 0 ∧ s.regs 47 = 0
  /-- The writes. -/
  framed : Framed m s.mem (lowest sp) 384
  /-- The saved words. -/
  kept : Kept s.mem sp vm ptr (word sig.length) cap bp ra w

/-- Writes to the lower part of the stack area. -/
theorem low_framed (h : Framed m out (lowest sp) 384) : Framed m out (lowest sp) 457 :=
  framed_part (off := 0) (by rwa [show lowest sp + 0 = lowest sp from BitVec.add_zero _])
    (by decide)

/-- A store at the bottom of the frame of the helper. -/
theorem slot_framed {off v : Word} {n : Nat} (fits : off.toNat + n ≤ 88) :
    Framed m (storeLE n m (frame sp + off) v) (lowest sp) 384 := by
  have := (Framed.write (m := m) (heap := m) (sp := frame sp) (size := 88) (v := v) fits
    (fun _ _ _ => rfl))
  rw [← (lowest_at sp).2.1] at this ⊢
  exact framed_part this (by decide)

private theorem add_zero' (a : Word) : a + 0 = a := BitVec.add_zero a

/-- The end of the search: there is no program and no witness. -/
theorem At.leave (h : At 501 m sp vm ptr cap bp ra g fs sig s) (none : s.regs 0 = 0)
    (code : Methods p s.mem) (read : UserSpan p.readable (frame sp) 161)
    (canonical : ra.toNat < 2 ^ 47) :
    Returns p s (fun t => t.pc = ra ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = bp ∧ t.regs 14 = g ∧
      t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = 0 ∧ t.regs 3 = 0 ∧
      Framed m t.mem (lowest sp) 384) := by
  obtain ⟨pc, ⟨top, thread, seg, lo, hi⟩, framed, kept⟩ := h
  obtain ⟨_, r, f, heap, tls⟩ := s
  dsimp only at pc top thread seg lo hi framed kept none code
  subst pc tls
  obtain ⟨last, t, run, dec, step, pc', rsp, rbp, g', fs', l, h, zero, zero', mem⟩ :=
    leaveNone (f := f) (fs := fs) code.build code.method read top none kept.empty kept.saved
      kept.dest canonical
  have restore : frame sp + 104 = sp + 8 :=
    (BitVec.add_assoc (frame sp) 96 8).symm.trans (congrArg (· + 8) (link sp))
  exact ⟨last, t, run, dec, step, pc', rsp.trans restore, rbp, g'.trans thread, fs', l.trans lo,
    h.trans hi, zero, zero', by rwa [mem]⟩

/-- For an input script with only pushes, IsPushOnlyScript returns true. -/
theorem At.scan (h : At 84 m sp vm ptr cap bp ra g fs sig s w) (no : s.regs 0 = 0)
    (code : Methods p m) (access : RedeemAccess p m sp g ptr cap sig)
    (read : UserSpan p.readable (frame sp) 161) (write : UserSpan p.writable (frame sp) 161)
    (marker : UserSpan p.readable (vm + 82) 1) (marked : readLE s.mem (vm + 82) 1 = 1)
    (some' : sig ≠ []) (pushes : Script.isPushOnly sig = true) :
    CheckedArrives p s (fun t => At 245 m sp vm ptr cap bp ra g fs sig t w ∧ t.regs 0 = 1) := by
  obtain ⟨pc, ⟨top, thread, seg, lo, hi⟩, framed, kept⟩ := h
  obtain ⟨_, r, f, heap, tls⟩ := s
  dsimp only at pc top thread seg lo hi framed kept no marked
  subst pc tls
  have full : word sig.length ≠ 0 := by
    intro zero
    have := congrArg BitVec.toNat zero
    have short := access.short
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact some' (List.length_eq_zero_iff.mp this)
  have now := code.after access.write (low_framed framed)
  obtain ⟨user, ⟨_, rs, f', _, tls⟩, one, rfl, top', bp', g', seg, l, h, x0, x3, x1, rfl⟩ :=
    callPushOnly (f := f) (fs := fs) now.build now.method read write top no kept.recv marker marked
      kept.start kept.size kept.most full
  dsimp only at top' bp' g' seg l h x0 x3 x1
  subst tls
  have pushed : Framed m (storeLE 8 heap (frame sp) (btcdAMD64BuildWitnessProgramBase + 245))
      (lowest sp) 384 := fun a n away => by
    have := slot_framed (m := heap) (sp := sp) (off := 0) (n := 8)
      (v := btcdAMD64BuildWitnessProgramBase + 245) (by decide)
    rw [add_zero'] at this
    exact (this a n away).trans (framed a n away)
  have env := access.after (low_framed pushed)
  have link₀ : readLE (storeLE 8 heap (frame sp) (btcdAMD64BuildWitnessProgramBase + 245))
      (frame sp) 8 = btcdAMD64BuildWitnessProgramBase + 245 := Scan.read_eight ..
  have base : Scan.frame (frame sp) - 8 = lowest sp + 184 := by
    simp [Scan.frame, frame, lowest, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  obtain ⟨_, t, two, _, step, pc', rsp, rbp, g₂, fs₂, l₂, h₂, yes, area, -⟩ :=
    PushOnly.returns_pushOnly (r := rs) (f := f') (fs := fs) (bytes := sig)
      (by rw [top', g', thread, x0]; exact env.push) env.scanned env.parsed
      (by
        rw [top', g', thread, base]
        exact env.deep (by decide))
      (by rw [top', link₀]; decide) (l.trans lo) (h.trans hi) x3 env.disabled
      (by rw [x0]; exact env.contents) env.live env.short (by rw [x1]; exact env.fits.1)
      (by rw [x1]; exact env.fits.2) pushes
  rw [top', link₀] at pc'
  rw [top'] at rsp
  rw [top', (lowest_at sp).2.2] at area
  have after := framed_part (n := 384) area (by decide)
  refine ⟨user, t, one.trans (two.tail step), ⟨pc', ⟨rsp, g₂.trans (g'.trans thread), fs₂, l₂, h₂⟩,
    fun a n away => (after a n away).trans (pushed a n away), ?_⟩, yes⟩
  refine (kept.after fun a n away => ?_).after after
  have := slot_framed (m := heap) (sp := sp) (off := 0) (n := 8)
    (v := btcdAMD64BuildWitnessProgramBase + 245) (by decide)
  rw [add_zero'] at this
  exact this a n away

/-- Then finalOpcodeData returns the last push of the input script. -/
theorem At.take (h : At 245 m sp vm ptr cap bp ra g fs sig s w) (yes : s.regs 0 = 1)
    (code : Methods p m) (access : RedeemAccess p m sp g ptr cap sig)
    (read : UserSpan p.readable (frame sp) 161) (write : UserSpan p.writable (frame sp) 161)
    (some' : sig ≠ []) (pushes : Script.isPushOnly sig = true) :
    CheckedArrives p s (fun t => At 293 m sp vm ptr cap bp ra g fs sig t w ∧
      FinalData.Slice ptr sig (FinalData.last sig) (t.regs 0) (t.regs 3) (t.regs 1)) := by
  obtain ⟨pc, ⟨top, thread, seg, lo, hi⟩, framed, kept⟩ := h
  obtain ⟨_, r, f, heap, tls⟩ := s
  dsimp only at pc top thread seg lo hi framed kept yes
  subst pc tls
  have now := code.after access.write (low_framed framed)
  obtain ⟨user, ⟨_, rs, f', _, tls⟩, one, rfl, top', bp', g', seg, l, h, x0, x3, x1, x7, rfl⟩ :=
    callFinal (f := f) (fs := fs) now.build now.method read write top yes kept.start kept.size
      kept.most
  dsimp only at top' bp' g' seg l h x0 x3 x1 x7
  subst tls
  have slot := slot_framed (m := heap) (sp := sp) (off := 0) (n := 8)
    (v := btcdAMD64BuildWitnessProgramBase + 293) (by decide)
  rw [add_zero'] at slot
  have pushed := fun a n away => (slot a n away).trans (framed a n away)
  have env := access.after (low_framed pushed)
  have link₀ : readLE (storeLE 8 heap (frame sp) (btcdAMD64BuildWitnessProgramBase + 293))
      (lowest sp + 296) 8 = btcdAMD64BuildWitnessProgramBase + 293 := by
    rw [(lowest_at sp).2.1]
    exact Scan.read_eight ..
  obtain ⟨_, t, two, _, step, pc', rsp, rbp, g₂, fs₂, l₂, h₂, slice, area⟩ :=
    FinalData.returns (r := rs) (f := f') (fs := fs) (b := lowest sp) (bytes := sig)
      (by rw [g', thread, x3]; exact env.final) env.taken env.parsed
      (top'.trans (lowest_at sp).2.1.symm) x0 x1 some' (l.trans lo) (h.trans hi)
      (by rw [link₀]; decide) (by rw [g', thread]; exact env.deep (by decide)) env.disabled
      (by rw [x3]; exact env.contents) env.live env.short (by rw [x7]; exact env.fits.1)
      (by rw [x7]; exact env.fits.2) (Spend.parses_of_isPushOnly pushes)
  rw [link₀] at pc'
  rw [x3] at slice
  have restore : lowest sp + 304 = frame sp + 8 :=
    (BitVec.add_assoc (lowest sp) 296 8).symm.trans (congrArg (· + 8) (lowest_at sp).2.1)
  have after := framed_part (off := 0) (n := 384)
    (by rwa [show lowest sp + 0 = lowest sp from BitVec.add_zero _]) (by decide)
  exact ⟨user, t, one.trans (two.tail step), ⟨pc', ⟨rsp.trans restore,
    g₂.trans (g'.trans thread), fs₂, l₂, h₂⟩, fun a n away => (after a n away).trans
      (pushed a n away), (kept.after slot).after after⟩, slice⟩

/-- If the last push is no witness program, then the search ends without one. -/
theorem At.test (h : At 293 m sp vm ptr cap bp ra g fs sig s w) {t : Script.Token}
    (slice : FinalData.Slice ptr sig t (s.regs 0) (s.regs 3) (s.regs 1))
    (code : Methods p m) (access : RedeemAccess p m sp g ptr cap sig)
    (read : UserSpan p.readable (frame sp) 161) (write : UserSpan p.writable (frame sp) 161)
    (absent : Script.witnessProgram? t.data = none) :
    CheckedArrives p s (fun u => At 501 m sp vm ptr cap bp ra g fs sig u w ∧ u.regs 0 = 0) := by
  obtain ⟨pc, ⟨top, thread, seg, lo, hi⟩, framed, kept⟩ := h
  obtain ⟨_, r, f, heap, tls⟩ := s
  dsimp only at pc top thread seg lo hi framed kept slice
  subst pc tls
  obtain ⟨size, most, limit, place⟩ := slice
  have now := code.after access.write (low_framed framed)
  have held (len : Word) : Framed heap (heldData heap (frame sp) (r 0) len (r 1)) (lowest sp) 384 :=
    fun a n away => (slot_framed (by decide) a n away).trans
      ((slot_framed (by decide) a n away).trans (slot_framed (by decide) a n away))
  by_cases none : t.data = []
  · rw [none] at size
    obtain ⟨user, u, run, pc', rsp, g', fs', l, h, zero, mem⟩ :=
      emptyData (f := f) (fs := fs) now.build now.method write read top size
    exact ⟨user, u, run, ⟨pc', ⟨rsp, g'.trans thread, fs', l.trans lo, h.trans hi⟩, by
      rw [mem]
      exact fun a n away => (held _ a n away).trans (framed a n away), by
      rw [mem]
      exact kept.after (held _)⟩, zero⟩
  obtain ⟨k, start, inside, bytes⟩ := place none
  have short := access.short
  have some' : r 3 ≠ 0 := by
    rw [size]
    intro zero
    have := congrArg BitVec.toNat zero
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact none (List.length_eq_zero_iff.mp this)
  obtain ⟨user, ⟨_, rs, f', _, tls⟩, one, rfl, top', g', seg, l, h, x0, x3, rfl⟩ :=
    testData (f := f) (fs := fs) now.build now.method write top some'
  dsimp only at top' g' seg l h x0 x3
  subst tls
  have slot := slot_framed (m := heldData heap (frame sp) (r 0) (r 3) (r 1)) (sp := sp) (off := 0)
    (n := 8) (v := btcdAMD64BuildWitnessProgramBase + 327) (by decide)
  rw [add_zero'] at slot
  have step₁ : Framed heap (storeLE 8 (heldData heap (frame sp) (r 0) (r 3) (r 1)) (frame sp)
      (btcdAMD64BuildWitnessProgramBase + 327)) (lowest sp) 384 :=
    fun a n away => (slot a n away).trans (held _ a n away)
  have pushed := fun a n away => (step₁ a n away).trans (framed a n away)
  have env := access.after (low_framed pushed)
  have now' := code.after access.write (low_framed pushed)
  have link₀ : readLE (storeLE 8 (heldData heap (frame sp) (r 0) (r 3) (r 1)) (frame sp)
      (btcdAMD64BuildWitnessProgramBase + 327)) (frame sp) 8 =
      btcdAMD64BuildWitnessProgramBase + 327 := Scan.read_eight ..
  have low := access.tables.1
  have cell : DisjointRead (frame sp + 8) 8 (r 0) t.data.length := by
    have := (low.storeField 304 8 (by decide)).field k t.data.length inside
    rwa [show lowest sp + BitVec.ofNat 64 304 = frame sp + 8 by
      rw [← (lowest_at sp).2.1, BitVec.add_assoc]; rfl, ← word, ← start] at this
  obtain ⟨_, u, two, _, step, pc', rsp, -, g₂, fs₂, l₂, h₂, no, mem⟩ :=
    returns_none (r := rs) (f := f') (fs := fs) (bytes := t.data) (data := r 0) now'.check now'.test
      ((textAway write now'.test).storeField 8 8 (by decide)) (write.field 8 8 (by decide)) top'
      (by simpa using read.field 0 8 (by decide)) (by rw [link₀]; decide) x0 (x3.trans size)
      (by omega) (by rw [start]; exact access.script.field k _ inside) cell
      (by
        intro i hi
        have at_ := env.contents (k + i) (by omega)
        have same : t.data[i] = sig[k + i] := by
          rw [List.getElem_of_eq bytes, List.getElem_take, List.getElem_drop]
        rw [same, ← at_]
        refine congrArg _ ?_
        rw [start, BitVec.add_assoc, word, word, word, BitVec.ofNat_add]) absent
  rw [link₀] at pc'
  have after : Framed heap u.mem (lowest sp) 384 := fun a n away => by
    rw [mem]
    exact (slot_framed (by decide) a n away).trans (step₁ a n away)
  have all := fun a n away => (after a n away).trans (framed a n away)
  obtain ⟨_, v, three, pc₃, rsp₃, g₃, fs₃, l₃, h₃, zero, mem₃⟩ :=
    noProgram (f := u.flags) (fs := u.fsBase) (code.after access.write (low_framed all)).build
      now.method read rsp no
  have here : (⟨btcdAMD64BuildWitnessProgramBase + 327, u.regs, u.flags, u.mem, u.fsBase⟩ : State) =
      u := by rw [← pc']
  rw [here] at three
  exact ⟨user, v, (one.trans (two.tail step)).trans three, ⟨pc₃, ⟨rsp₃,
    g₃.trans (g₂.trans (g'.trans thread)), fs₃.trans fs₂, l₃.trans (l₂.trans (l.trans lo)),
    h₃.trans (h₂.trans (h.trans hi))⟩, by rwa [mem₃], by
      rw [mem₃]
      exact kept.after after⟩, zero⟩

/-- For a P2SH input, the helper finds no witness program in the locking script. It
keeps the byte that tells whether there is a witness. -/
theorem enter (pc : s.pc = btcdAMD64BuildWitnessProgramBase) (stack : s.regs 4 = sp)
    (dest : readLE s.mem sp 8 = ra)
    (engine : s.regs 0 = vm) (start : s.regs 3 = ptr) (size : s.regs 1 = word sig.length)
    (most : s.regs 7 = cap) (lock : s.regs 6 = data) (len : s.regs 8 = word bytes.length)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0)
    (bound : bytes.length < 2 ^ 64) (hash : Script.witnessProgram? bytes = none)
    (code : Methods p s.mem) (access : RedeemAccess p s.mem sp (s.regs 14) ptr cap sig)
    (read : UserSpan p.readable (frame sp) 161) (write : UserSpan p.writable (frame sp) 161)
    (safe : DisjointRead (lowest sp) 457 (vm + 82) 1) (marked : readLE s.mem (vm + 82) 1 = 1)
    (script : UserSpan p.readable data bytes.length)
    (outside : DisjointRead (frame sp) 161 data bytes.length)
    (contents : ∀ i (hi : i < bytes.length), s.mem (data + word i) = bytes[i].toBitVec) :
    CheckedArrives p s (fun u => ∃ heap, Framed s.mem heap (lowest sp) 457 ∧
      At 84 heap sp vm ptr cap (s.regs 5) ra (s.regs 14) s.fsBase sig u
        (((s.regs 10).truncate 8).zeroExtend 64) ∧ u.regs 0 = 0 ∧
      readLE u.mem (vm + 82) 1 = 1) := by
  obtain ⟨user, ⟨_, args, fl, heap, tls⟩, first, ⟨rfl, top, base, tg, seg, low, high, addr, length,
      _, keep, back, saved, link₀, recv, given⟩, slot, count, cap₀, -⟩ :=
    callCheckSlots (fs := s.fsBase) (f := s.flags) (b := (s.regs 10).truncate 8) code.build
      code.method write (stack.trans (link sp).symm) access.guard
      (by
        have := access.deep (off := 392) (by decide)
        rw [link]
        rwa [(lowest_at sp).1] at this) rfl
  dsimp only at top base tg seg low high addr length keep back saved link₀ recv given
  dsimp only at slot count cap₀
  subst tls
  have same : (⟨btcdAMD64BuildWitnessProgramBase, s.regs, s.flags, s.mem, s.fsBase⟩ : State) = s :=
    by rw [← pc]
  rw [same] at first
  have opening : Framed s.mem heap (lowest sp) 457 := by
    rw [← (lowest_at sp).2.1] at keep
    exact framed_part keep (by decide)
  have now := code.after access.write opening
  have kept : Kept heap sp vm ptr (word sig.length) cap (s.regs 5) ra
      (((s.regs 10).truncate 8).zeroExtend 64) :=
    ⟨recv.trans engine, slot.trans start, count.trans size, cap₀.trans most, given, saved,
      link₀.trans (by rw [link]; exact dest)⟩
  obtain ⟨_, u, two, _, step, pc', rsp, -, g₂, fs₂, l₂, h₂, no, mem⟩ :=
    returns_none (r := args) (f := fl) (fs := s.fsBase) (bytes := bytes) (data := data) now.check
      now.test ((textAway write now.test).storeField 8 8 (by decide)) (write.field 8 8 (by decide))
      top (by simpa using read.field 0 8 (by decide)) (by rw [back]; decide) (addr.trans lock)
      (length.trans len) bound script (outside.storeField 8 8 (by decide))
      (fun i hi => (keep.byte outside hi).trans (contents i hi)) hash
  rw [back] at pc'
  have small : Framed heap u.mem (lowest sp) 384 := by
    rw [mem]
    exact slot_framed (by decide)
  refine ⟨by rw [← same]; exact user, u, first.trans (two.tail step), heap, opening, ⟨pc',
    ⟨rsp, g₂.trans tg, fs₂, l₂.trans (low.trans lo), h₂.trans (high.trans hi)⟩, small,
    kept.after small⟩, no, ?_⟩
  rw [low_framed small _ _ safe, opening _ _ safe]
  exact marked

/-- For a P2SH input whose input script has only pushes, the search ends without a
witness program if the redeem script is none. The helper still has the byte that tells
whether there is a witness. -/
theorem misses (pc : s.pc = btcdAMD64BuildWitnessProgramBase) (stack : s.regs 4 = sp)
    (dest : readLE s.mem sp 8 = ra)
    (engine : s.regs 0 = vm) (start : s.regs 3 = ptr) (size : s.regs 1 = word sig.length)
    (most : s.regs 7 = cap) (lock : s.regs 6 = data) (len : s.regs 8 = word bytes.length)
    (lo : s.regs 46 = 0) (hi : s.regs 47 = 0)
    (bound : bytes.length < 2 ^ 64) (hash : Script.witnessProgram? bytes = none)
    (pushes : Script.isPushOnly sig = true)
    (absent : Script.witnessProgram? (FinalData.last sig).data = none)
    (code : Methods p s.mem) (access : RedeemAccess p s.mem sp (s.regs 14) ptr cap sig)
    (read : UserSpan p.readable (frame sp) 161) (write : UserSpan p.writable (frame sp) 161)
    (marker : UserSpan p.readable (vm + 82) 1) (safe : DisjointRead (lowest sp) 457 (vm + 82) 1)
    (marked : readLE s.mem (vm + 82) 1 = 1)
    (script : UserSpan p.readable data bytes.length)
    (outside : DisjointRead (frame sp) 161 data bytes.length)
    (contents : ∀ i (hi : i < bytes.length), s.mem (data + word i) = bytes[i].toBitVec) :
    ∃ v heap, CheckedTrace p s v ∧ Framed s.mem heap (lowest sp) 457 ∧
      At 501 heap sp vm ptr cap (s.regs 5) ra (s.regs 14) s.fsBase sig v
        (((s.regs 10).truncate 8).zeroExtend 64) ∧ v.regs 0 = 0 := by
  obtain ⟨_, u, first, heap, opening, here, no, mark⟩ := enter pc stack dest engine start size most
    lock len lo hi bound hash code access read write safe marked script outside contents
  have now := code.after access.write opening
  have env := access.after opening
  by_cases none : sig = []
  · obtain ⟨here, ⟨top, thread, seg, lo, hi⟩, framed, kept⟩ := here
    have code := now.after access.write (low_framed framed)
    obtain ⟨_, v, run, pc, rsp, g', fs', l, h, zero, mem⟩ :=
      skipPushOnly (f := u.flags) (fs := u.fsBase) code.build code.method read top no kept.recv
        marker mark (by rw [kept.size, none]; rfl)
    rw [← here] at run
    exact ⟨v, heap, first.trans run, opening, ⟨pc, ⟨rsp, g'.trans thread, fs'.trans seg,
      l.trans lo, h.trans hi⟩, by rwa [mem], by rwa [mem]⟩, zero⟩
  obtain ⟨_, v, one, at₁, yes⟩ := here.scan no now env read write marker mark none pushes
  obtain ⟨_, w, two, at₂, slice⟩ := at₁.take yes now env read write none pushes
  obtain ⟨_, x, three, at₃, zero⟩ := at₂.test slice now env read write absent
  exact ⟨x, heap, first.trans (one.trans (two.trans three)), opening, at₃, zero⟩

/-- For a P2SH input whose input script has only pushes, buildWitnessProgram returns
a nil error if the redeem script is no witness program and the witness is empty. It
does not change the engine. -/
theorem returns_redeem (pc : s.pc = btcdAMD64BuildWitnessProgramBase) (stack : s.regs 4 = sp)
    (dest : readLE s.mem sp 8 = ra) (canonical : ra.toNat < 2 ^ 47)
    (engine : s.regs 0 = vm) (start : s.regs 3 = ptr) (size : s.regs 1 = word sig.length)
    (most : s.regs 7 = cap) (lock : s.regs 6 = data) (len : s.regs 8 = word bytes.length)
    (empty : (s.regs 10).truncate 8 = 0) (lo : s.regs 46 = 0) (hi : s.regs 47 = 0)
    (bound : bytes.length < 2 ^ 64) (hash : Script.witnessProgram? bytes = none)
    (pushes : Script.isPushOnly sig = true)
    (absent : Script.witnessProgram? (FinalData.last sig).data = none)
    (code : Methods p s.mem) (access : RedeemAccess p s.mem sp (s.regs 14) ptr cap sig)
    (read : UserSpan p.readable (frame sp) 161) (write : UserSpan p.writable (frame sp) 161)
    (marker : UserSpan p.readable (vm + 82) 1) (safe : DisjointRead (lowest sp) 457 (vm + 82) 1)
    (marked : readLE s.mem (vm + 82) 1 = 1)
    (script : UserSpan p.readable data bytes.length)
    (outside : DisjointRead (frame sp) 161 data bytes.length)
    (contents : ∀ i (hi : i < bytes.length), s.mem (data + word i) = bytes[i].toBitVec) :
    Returns p s (fun t =>
      t.pc = ra ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = s.regs 5 ∧ t.regs 14 = s.regs 14 ∧
      t.fsBase = s.fsBase ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = 0 ∧ t.regs 3 = 0 ∧
      Framed s.mem t.mem (lowest sp) 457) := by
  obtain ⟨v, heap, run, opening, last, zero⟩ := misses pc stack dest engine start size most lock len
    lo hi bound hash pushes absent code access read write marker safe marked script outside contents
  rw [empty] at last
  have now := code.after access.write opening
  obtain ⟨before, t, tail, dec, final, pc₃, rsp₃, bp₃, g₃, fs₃, l₃, h₃, z, z', area⟩ :=
    last.leave zero (now.after access.write (low_framed last.framed)) read canonical
  exact ⟨before, t, run.trans tail, dec, final, pc₃, rsp₃,
    bp₃, g₃, fs₃, l₃, h₃, z, z', fun a n away => (low_framed area a n away).trans
      (opening a n away)⟩

end BtcLean.Impl.ISA.X86.BuildWitness
