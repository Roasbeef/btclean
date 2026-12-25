import BtcLean.Impl.ISA.RV64.BuildWitnessRedeemCalls

/-!
# btcd's search in a P2SH input on RV64

btcd's `buildWitnessProgram` looks for a witness program in the output script and, for a
P2SH input, in the redeem script.

Checked claims:

* `enter`: the output script is no witness program, and the arguments are saved.
* `At.test`: the redeem script is no witness program.
* `misses`: then the search ends without a program.
* `returns_redeem`: if the witness is empty, the function returns a nil error. It writes
  only to its stack area.
-/

namespace BtcLean.Impl.ISA.RV64.BuildWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (LiveTables word)
open BtcLean.Impl.ISA.FinalToken (last Slice)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m heap out : Memory}
  {sp vm data ptr cap ra g bit place : Word} {bytes sig : List UInt8} {s : State}

/-- The words of the last push lie in the lower part of the stack area. -/
theorem heldData_framed (m : Memory) (sp ptr len cap : Word) :
    Framed m (heldData m sp ptr len cap) (lowest sp) 416 :=
  fun a n away => (slot_framed (by decide) a n away).trans
    ((slot_framed (by decide) a n away).trans (slot_framed (by decide) a n away))

/-- They keep the return address. -/
theorem heldData_link (m : Memory) (sp ptr len cap : Word) :
    readLE (heldData m sp ptr len cap) sp 8 = readLE m sp 8 := by
  suffices h : readLE (heldData m sp ptr len cap) (sp + 0) 8 = readLE m (sp + 0) 8 by simpa using h
  unfold heldData
  simp (disch := decide) only [DisjointRead.read_field]

/-- If the last push is no witness program, then the search ends without one. -/
theorem At.test (h : At (btcdRV64BuildWitnessProgramBase + 244) m sp vm ptr cap ra g bit sig s)
    {t : Script.Token} (slice : Slice ptr sig t (s.regs 10) (s.regs 11) (s.regs 12))
    (code : Methods p m) (access : RedeemAccess p m sp g ptr cap sig)
    (absent : Script.witnessProgram? t.data = none) :
    CheckedArrives p s (At (ending bit) m sp vm ptr cap ra g bit sig) := by
  obtain ⟨pc, ⟨top, thread⟩, framed, kept⟩ := h
  obtain ⟨_, r, heap⟩ := s
  dsimp only at pc top thread framed kept slice
  subst pc
  obtain ⟨size, most, limit, place⟩ := slice
  have now := code.after access.write (low_framed framed)
  have write := RedeemAccess.own access.write
  have read := RedeemAccess.own access.read
  have aligned := lined access.aligned
  have away := FinalData.textAway write now.1.2.2
  have held (len : Word) := heldData_framed heap sp (r 10) len (r 12)
  have link (len : Word) := heldData_link heap sp (r 10) len (r 12)
  by_cases none : t.data = []
  · rw [none] at size
    obtain ⟨u, run, pc', rsp, g', mem⟩ :=
      emptyData now.1.1 now.1.2 away write read aligned top size kept.2.2.2.2.2
    refine ⟨u, run, pc', ⟨rsp, g'.trans thread⟩, ?_, ?_⟩
    · rw [mem]
      exact fun a n away => (held _ a n away).trans (framed a n away)
    · rw [mem]
      exact kept.after (held _) (link _)
  obtain ⟨k, start, inside, bytes⟩ := place none
  have short := access.short
  have some' : r 11 ≠ 0 := by
    rw [size]
    intro zero
    have := congrArg BitVec.toNat zero
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact none (List.length_eq_zero_iff.mp this)
  obtain ⟨⟨_, rs, mem⟩, one, rfl, back, top', g', a0, a1, -, same⟩ :=
    testData now.1.1 now.1.2 away write aligned top some'
  dsimp only at back top' g' a0 a1 same
  subst mem
  have pushed := fun a n away => (held (r 11) a n away).trans (framed a n away)
  have env := access.after (low_framed pushed)
  have now' := code.after access.write (low_framed pushed)
  have low := access.tables.1
  have cell : DisjointRead (sp + 8) 8 (r 10) t.data.length := by
    have := (low.storeField 360 8 (by decide)).field k t.data.length inside
    rwa [show lowest sp + BitVec.ofNat 64 360 = sp + 8 by
      conv_rhs => rw [← (lowest_at sp).1]
      rw [BitVec.add_assoc]; rfl, ← word, ← start] at this
  obtain ⟨_, u, two, _, step, pc', rsp, g₂, no, mem⟩ :=
    returns_none (r := rs) (bytes := t.data) (data := r 10) now'.2.1 now'.2.2
      ((FinalData.textAway write now'.2.2.2).storeField 8 8 (by decide))
      (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) top'
      (by rw [back]; decide +kernel) a0 (a1.trans size) (by omega)
      (by rw [start]; exact access.script.field k _ inside) cell
      (by
        intro i hi
        have at_ := env.contents (k + i) (by omega)
        have same : t.data[i] = sig[k + i] := by
          rw [List.getElem_of_eq bytes, List.getElem_take, List.getElem_drop]
        rw [same, ← at_]
        refine congrArg _ ?_
        rw [start, BitVec.add_assoc, word, word, word, BitVec.ofNat_add]) absent
  have after : Framed heap u.mem (lowest sp) 416 := by
    rw [mem]
    exact fun a n away => (slot_framed (by decide) a n away).trans (held _ a n away)
  have saved : Kept u.mem sp vm ptr (word sig.length) cap ra bit := by
    refine kept.after after ?_
    rw [mem]
    refine Eq.trans ?_ (link (r 11))
    suffices h : ∀ m : Memory, readLE (storeLE 8 m (sp + 8) (r 10)) (sp + 0) 8 =
        readLE m (sp + 0) 8 by simpa using h _
    intro m
    simp (disch := decide) only [DisjointRead.read_field]
  obtain ⟨_, u, heap'⟩ := u
  dsimp only at pc' rsp g₂ no mem after saved
  rw [back] at pc'
  subst pc'
  have now₂ := now.after access.write (low_framed after)
  obtain ⟨v, three, pc₃, rsp₃, g₃, mem₃⟩ :=
    noProgram now₂.1.1 now₂.1.2 read aligned rsp no saved.2.2.2.2.2
  refine ⟨v, one.trans ((two.tail step).trans three), pc₃,
    ⟨rsp₃, g₃.trans (g₂.trans (g'.trans thread))⟩, ?_, ?_⟩
  · rw [mem₃]
    exact fun a n away => (after a n away).trans (framed a n away)
  · rwa [mem₃]

/-- For an output script that is no witness program, the function looks at the P2SH
mark of the engine next. -/
theorem enter (pc : s.pc = btcdRV64BuildWitnessProgramBase) (stack : s.regs 2 = sp + 88)
    (size : s.regs 12 = word sig.length) (len : s.regs 15 = word bytes.length)
    (witness : s.regs 17 = s.regs 17 &&& 1) (bound : bytes.length < 2 ^ 64)
    (hash : Script.witnessProgram? bytes = none) (code : Methods p s.mem)
    (access : RedeemAccess p s.mem sp (s.regs 27) (s.regs 11) (s.regs 13) sig)
    (script : Span p.readable (s.regs 14) bytes.length)
    (outside : DisjointRead sp 153 (s.regs 14) bytes.length)
    (contents : ∀ i (hi : i < bytes.length), s.mem (s.regs 14 + word i) = bytes[i].toBitVec) :
    CheckedArrives p s (fun u => ∃ heap, Framed s.mem heap (lowest sp) 505 ∧
      readLE heap (sp + 88) 8 = readLE s.mem (sp + 88) 8 ∧
      At (btcdRV64BuildWitnessProgramBase + 90) heap sp (s.regs 10) (s.regs 11) (s.regs 13)
        (s.regs 1) (s.regs 27) (s.regs 17) sig u ∧ u.regs 10 = 0) := by
  obtain ⟨_, r, m⟩ := s
  dsimp only at pc stack size len witness code access script outside contents ⊢
  subst pc
  have write := RedeemAccess.own access.write
  have aligned := lined access.aligned
  obtain ⟨⟨_, args, heap⟩, first, rfl, back, top, tg, addr, length, keep, outer, saved⟩ :=
    callTestInput code write aligned stack access.guard
      (by
        have := access.deep (off := 440) (by decide)
        rw [stack]
        rwa [show lowest sp + 440 = sp + 88 by
          conv_rhs => rw [← (lowest_at sp).1]
          rw [BitVec.add_assoc]; rfl] at this) witness
  dsimp only at back top tg addr length keep outer saved
  rw [size] at saved
  have opening : Framed m heap (lowest sp) 505 := by
    refine framed_part (off := 352) (k := 153) ?_ (by decide)
    rwa [(lowest_at sp).1]
  have now := code.after access.write opening
  obtain ⟨_, u, two, _, step, pc', rsp, g₂, no, mem⟩ :=
    returns_none (r := args) (bytes := bytes) (data := r 14) now.2.1 now.2.2
      ((FinalData.textAway write now.2.2.2).storeField 8 8 (by decide))
      (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) top
      (by rw [back]; decide +kernel) addr (length.trans len) bound script
      (outside.storeField 8 8 (by decide))
      (fun i hi => (keep.byte outside hi).trans (contents i hi)) hash
  have small : Framed heap u.mem (lowest sp) 416 := by
    rw [mem]
    exact slot_framed (by decide)
  refine ⟨u, first.trans (two.tail step), heap, opening, outer, ⟨pc'.trans back,
    ⟨rsp, g₂.trans tg⟩, small, saved.after small ?_⟩, no⟩
  rw [mem]
  suffices h : ∀ m : Memory, readLE (storeLE 8 m (sp + 8) (r 14)) (sp + 0) 8 =
      readLE m (sp + 0) 8 by simpa using h heap
  intro m
  simp (disch := decide) only [DisjointRead.read_field]

/-- For a P2SH input whose input script has only pushes, the search ends without a
witness program if the redeem script is none. -/
theorem misses (pc : s.pc = btcdRV64BuildWitnessProgramBase) (stack : s.regs 2 = sp + 88)
    (size : s.regs 12 = word sig.length) (len : s.regs 15 = word bytes.length)
    (witness : s.regs 17 = s.regs 17 &&& 1) (bound : bytes.length < 2 ^ 64)
    (hash : Script.witnessProgram? bytes = none) (pushes : Script.isPushOnly sig = true)
    (absent : Script.witnessProgram? (last sig).data = none) (code : Methods p s.mem)
    (access : RedeemAccess p s.mem sp (s.regs 27) (s.regs 11) (s.regs 13) sig)
    (marker : DataAccess p.readable (s.regs 10 + 82) 1)
    (safe : DisjointRead (lowest sp) 505 (s.regs 10 + 82) 1)
    (marked : readLE s.mem (s.regs 10 + 82) 1 = 1)
    (script : Span p.readable (s.regs 14) bytes.length)
    (outside : DisjointRead sp 153 (s.regs 14) bytes.length)
    (contents : ∀ i (hi : i < bytes.length), s.mem (s.regs 14 + word i) = bytes[i].toBitVec) :
    ∃ v heap, CheckedTrace p s v ∧ Framed s.mem heap (lowest sp) 505 ∧
      readLE heap (sp + 88) 8 = readLE s.mem (sp + 88) 8 ∧
      At (ending (s.regs 17)) heap sp (s.regs 10) (s.regs 11) (s.regs 13) (s.regs 1) (s.regs 27)
        (s.regs 17) sig v := by
  obtain ⟨u, first, heap, opening, outer, here, no⟩ :=
    enter pc stack size len witness bound hash code access script outside contents
  have now := code.after access.write opening
  have env := access.after opening
  have mark : readLE u.mem (s.regs 10 + 82) 1 = 1 := by
    rw [low_framed here.framed _ _ safe, opening _ _ safe]
    exact marked
  by_cases none : sig = []
  · obtain ⟨here, ⟨top, thread⟩, framed, kept⟩ := here
    have code := now.after access.write (low_framed framed)
    obtain ⟨_, u, mem⟩ := u
    dsimp only at here top thread framed kept no mark code
    subst here
    obtain ⟨v, run, pc, rsp, g', mem⟩ :=
      skipPushOnly code.1.1 code.1.2 (RedeemAccess.own access.read) (lined access.aligned) top no
        kept.2.1 marker mark (by rw [kept.2.2.2.1, none]; rfl) kept.2.2.2.2.2
    exact ⟨v, heap, first.trans run, opening, outer, ⟨pc, ⟨rsp, g'.trans thread⟩, by rwa [mem],
      by rwa [mem]⟩⟩
  obtain ⟨v, one, at₁, yes⟩ := here.scan no now env marker mark none pushes
  obtain ⟨w, two, at₂, slice⟩ := at₁.take yes now env none pushes
  obtain ⟨x, three, at₃⟩ := at₂.test slice now env absent
  exact ⟨x, heap, first.trans (one.trans (two.trans three)), opening, outer, at₃⟩

/-- For a P2SH input whose input script has only pushes, `buildWitnessProgram` returns
a nil error if the redeem script is no witness program and the witness is empty. It
does not change the engine. -/
theorem returns_redeem (pc : s.pc = btcdRV64BuildWitnessProgramBase) (stack : s.regs 2 = sp + 88)
    (size : s.regs 12 = word sig.length) (len : s.regs 15 = word bytes.length)
    (empty : s.regs 17 = 0) (even : s.regs 1 &&& ~~~1 = s.regs 1) (bound : bytes.length < 2 ^ 64)
    (hash : Script.witnessProgram? bytes = none) (pushes : Script.isPushOnly sig = true)
    (absent : Script.witnessProgram? (last sig).data = none) (code : Methods p s.mem)
    (access : RedeemAccess p s.mem sp (s.regs 27) (s.regs 11) (s.regs 13) sig)
    (marker : DataAccess p.readable (s.regs 10 + 82) 1)
    (safe : DisjointRead (lowest sp) 505 (s.regs 10 + 82) 1)
    (marked : readLE s.mem (s.regs 10 + 82) 1 = 1)
    (script : Span p.readable (s.regs 14) bytes.length)
    (outside : DisjointRead sp 153 (s.regs 14) bytes.length)
    (contents : ∀ i (hi : i < bytes.length), s.mem (s.regs 14 + word i) = bytes[i].toBitVec) :
    Returns p s (fun t =>
      t.pc = s.regs 1 ∧ t.regs 2 = sp + 88 ∧ t.regs 27 = s.regs 27 ∧ t.regs 10 = 0 ∧
      t.regs 11 = 0 ∧ Framed s.mem t.mem (lowest sp) 505 ∧
      readLE t.mem (sp + 88) 8 = readLE s.mem (sp + 88) 8) := by
  obtain ⟨v, heap, run, opening, outer, pc', ⟨top, thread⟩, framed, kept⟩ :=
    misses pc stack size len (by rw [empty]; rfl) bound hash pushes absent code access marker safe
      marked script outside contents
  obtain ⟨_, v, mem⟩ := v
  dsimp only at pc' top thread framed kept
  rw [empty] at pc'
  change _ = btcdRV64BuildWitnessProgramBase + 474 at pc'
  subst pc'
  have now := (code.after access.write opening).after access.write (low_framed framed)
  obtain ⟨before, t, tail, dec, final, pc₃, rsp₃, g₃, mem₃, z, z'⟩ :=
    leaveNil now.1.1 now.1.2 top kept.1 even
      ⟨lined access.aligned, by simpa using (RedeemAccess.own access.read).field 0 8 (by decide)⟩
  refine ⟨before, t, run.trans tail, dec, final, pc₃, rsp₃, g₃.trans thread, z, z', ?_, ?_⟩
  · rw [mem₃]
    exact fun a n away => (low_framed framed a n away).trans (opening a n away)
  · rw [mem₃]
    refine (framed _ _ ?_).trans outer
    have far : DisjointRead (lowest sp + 0#64) 416 (lowest sp + 440) 8 :=
      DisjointRead.atOffsets _ (by decide)
    rwa [BitVec.add_zero, show lowest sp + 440 = sp + 88 by
      conv_rhs => rw [← (lowest_at sp).1]
      rw [BitVec.add_assoc]; rfl] at far

end BtcLean.Impl.ISA.RV64.BuildWitness
