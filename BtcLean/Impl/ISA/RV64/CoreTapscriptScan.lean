import BtcLean.Impl.ISA.RV64.CoreExecuteVerdict
import BtcLean.Impl.ISA.RV64.CoreTapscriptScanCode
import BtcLean.Impl.ISA.Spend.SuccessScan

/-!
  # The OP_SUCCESS scan of RV64 ExecuteWitnessScript

  The loop of the scan starts with the cursor at byte `k` of the tapscript.
  Each round reads one token with GetScriptOp and tests its opcode with
  IsOpSuccess, until the script ends, a read fails or an OP_SUCCESS appears.
  The script stack and the variables of the frame stay the same.

  Checked claims:
  * `scanRun`: the scan leaves where the reference scan of BIP342 says.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend (scan_read)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (OpSuccessScan)
open CoreEval (Regs StaticWord)
open CoreScriptHash (VerifySite headRegs)
open CoreSpend hiding Linked
open CoreWitness
open StackBlock (spots)

set_option maxRecDepth 65536

/-- What a tapscript needs besides the setting of the call: the test for
OP_SUCCESS and its constant. -/
structure TapLinked (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory) :
    Prop where
  /-- The function is mapped. -/
  test : TestLinked p base
  /-- The constant with one bit for each opcode. -/
  bits : StaticWord p H S base bitsAt 8 successBits

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {C : ExecuteCall} {mine : List (Word × Nat)} {k cap : Nat} {out : Word}
  {rows : List StackRow} {post : State → Prop}

/-- The function is mapped at every later point. -/
theorem TestLinked.work {cell : Word} {m : Memory} (h : TestLinked p base)
    (ses : Session p H lib S base cell) (work : HeapWork H S base m mine k) : TestLinked p m :=
  ⟨work.keeps.mapped (fun i lt => by
    by_contra free
    exact p.protectedCode _ (h.2.2.2 i lt) (H.usable _ _ free).2)
    (fun _ mem => writeApart (List.mem_singleton.mp mem ▸ ses.write) h.2.2) h.1, h.2⟩

/-- Where each outcome of the scan leaves. The stage is that of the start of
the scan. -/
def ScanLeft (H : Heap (Data p)) (S : Word × Nat) (base start : Memory) (C : ExecuteCall)
    (mine : List (Word × Nat)) (k : Nat) (out : Word) (cap : Nat) (rows : List StackRow)
    (outcome : OpSuccessScan) (v : State) : Prop :=
  ExecuteStage H S base start C mine k v.mem C.cells out cap rows ∧
    match outcome with
    | .exhausted => VerifySite C.scanning (executeEntry + 450) v
    | .malformed => VerifySite (C.freeing 0 out (out + word (24 * rows.length)))
        (executeEntry + (if rows = [] then 296 else 272)) v ∧ readLE v.mem C.err 4 = 15
    | .found => VerifySite (C.freeing 1 out (out + word (24 * rows.length)))
        (executeEntry + (if rows = [] then 296 else 272)) v ∧ readLE v.mem C.err 4 = 0

/-- The slots of the scan and of its two callees. -/
def scanSlots : List (Word × Nat) := readSlots 24#64 20#64 ++ testSlots

/-- Stores to these slots keep the stage. -/
private theorem scanKept {m heap : Memory} (fixed : ExecuteFixed p H lib S base C)
    (h : ExecuteStage H S base start C mine k m C.cells out cap rows)
    {os : List (Word × Nat)} (keep : Changes (spots C.sp os) m heap) (fit : executeShape.Fits os)
    (gap : ∀ o ∈ os, SlotsApart o (32#64, 24))
    (above : ∀ o ∈ os, ∀ z ∈ cellSlots C.cells, SlotsApart o z) :
    ExecuteStage H S base start C mine k heap C.cells out cap rows := by
  have keep : Changes ([] ++ spots C.sp os) m heap := keep
  exact h.changes fixed keep (by simp) fit gap (h.state.kept fixed
    (h.state.own fixed keep (by simp) fit) (by simp) above execute_clear.fits)

/-- The slots of the reader and of the test miss the variables. -/
private theorem scanAbove : ∀ o ∈ scanSlots, ∀ z ∈ cellSlots C.cells, SlotsApart o z := by
  simp only [ExecuteCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

/-- The loop follows the reference scan of the rest of the script. -/
private theorem scanLoop (world : ExecuteSetting p H lib S base start C)
    (tap : TapLinked p H S base) (policy : C.flags &&& 524288#64 = 0) (d : Nat) :
    ∀ (i : Nat) (u : State), C.code.length - i = d → i ≤ C.code.length →
      ExecuteStage H S base start C mine k u.mem C.cells out cap rows →
      VerifySite C.scanning (scanAt (readLE u.mem (C.script + 28#64) 4)) u →
      u.regs 15 = readLE u.mem (C.script + 28#64) 4 → u.regs 14 = C.data + word i →
      readLE u.mem (C.sp + 24#64) 8 = C.data + word i →
      ∃ v, CheckedTrace p u v ∧
        ScanLeft H S base start C mine k out cap rows (OpSuccessScan.scan (C.code.drop i)) v := by
  have fixed := world.fixed
  have room := fixed.room
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i u size inside h site field cur iter
    have linked := world.linked.work fixed.ses h.state.work
    obtain ⟨names, trail, listed⟩ := h.state.trail
    have script := world.input.now trail
    have small := script.small
    have fits := fixed.ses.ends script.read
    obtain ⟨pcU, r, m⟩ := u
    obtain ⟨pc, hold⟩ := site
    dsimp only at *
    subst pc
    obtain ⟨c, path, holdC, sameC, stage⟩ := scanHead linked hold script.object script.objectRead
      script.even small inside fits field cur
    by_cases end_ : i = C.code.length
    · rw [ite_eq_left end_] at stage
      rw [end_, List.drop_length, OpSuccessScan.scan]
      exact ⟨c, path, sameC ▸ h, stage, holdC⟩
    rw [ite_eq_right end_] at stage
    obtain ⟨pcC, linkC, r10, r11, r12, r13⟩ := stage
    have count : (C.code.drop i).length = C.code.length - i := List.length_drop
    have part : Part (C.data + word i, (C.code.drop i).length) (C.data, C.code.length) := by
      refine Part.at_ (s := (C.data, C.code.length)) (word i) _ ?_
      rw [X86.Counts.value (by omega), count]
      exact (Nat.add_sub_cancel' inside).le
    have endAt : C.data + word C.code.length = C.data + word i + word (C.code.drop i).length := by
      rw [count, BitVec.add_assoc, X86.Counts.add, Nat.add_sub_cancel' inside]
    have piece : ShaReply.argument m (C.data + word i) (word (C.code.drop i).length) =
        C.code.drop i := by
      have := slice_part script.bytes (q := i) (n := C.code.length - i) (by omega) (by omega)
      rw [count, this]
      exact List.take_of_length_le (by rw [count])
    have readPart : Span p.readable (C.data + word i) (C.code.drop i).length :=
      span_part script.read part ⟨_, fixed.ses.last⟩
    subst sameC
    have seen := fixed.frame.seen fixed.ses h.state.work
    rw [world.guard] at seen
    have away : Apart (executeShape.range C.sp) (C.data, C.code.length) :=
      world.input.clear _ List.mem_cons_self
    obtain ⟨v, path2, siteV, same, result⟩ := readToken (it := 24#64) (op := 20#64)
      (depth := 67520) (size := 176) (by decide)
      (fixed.ses.code h.state.work) (g := c.regs) (sp := C.sp)
      ⟨pcC, rfl, linkC, (executeRegs (headRegs holdC)).1, fun _ _ => rfl⟩ (by decide) room seen
      r10 r12 r13 (r11.trans endAt) iter (away.mono_right part).reads
      readPart (by omega) (fixed.ses.ends readPart) piece
    have regsV := returnRegs holdC siteV scanningOwn
    have hV := scanKept fixed h same (by decide) (by decide) fun o mem =>
      scanAbove o (List.mem_append_left _ mem)
    have linkedV := world.linked.work fixed.ses hV.state.work
    have first := hV.stack.first
    have last := hV.stack.last
    rw [BitVec.add_assoc] at last
    have few : rows.length ≤ 8000512 := by have := hV.stack.fits; have := hV.stack.small; omega
    have some : C.code.drop i ≠ [] := by
      intro none
      have := congrArg List.length none
      rw [count, List.length_nil] at this
      omega
    obtain ⟨pcV, rV, mV⟩ := v
    obtain ⟨pcE, -, -⟩ := siteV
    dsimp only at *
    subst pcE
    rcases scan_read result some with ⟨zero, verdict⟩ | ⟨one, o, j, byte, opcode, pos, fit, moved,
      verdict⟩
    · obtain ⟨x, path3, stage⟩ := scanRead linkedV room regsV (.inl zero) first last world.errSome
        world.errWrite
      rw [ite_eq_left zero] at stage
      obtain ⟨pcX, regsX, memX⟩ := stage
      simp only [end_start few] at pcX
      rw [verdict]
      exact ⟨x, (path.trans path2).trans path3, hV.stored fixed memX, ⟨pcX, regsX⟩,
        memX ▸ status_read (by decide)⟩
    obtain ⟨x, path3, stage⟩ := scanRead linkedV room regsV (.inr one) first last world.errSome
      world.errWrite
    rw [ite_eq_right (by rw [one]; decide)] at stage
    obtain ⟨regsX, memX, pcX, linkX, argX⟩ := stage
    rw [← memX] at hV opcode moved first last
    have seenX := fixed.frame.seen fixed.ses hV.state.work
    rw [world.guard] at seenX
    obtain ⟨y, path4, siteY, sameY, bit⟩ := isOpSuccess (g := x.regs)
      (tap.test.work fixed.ses hV.state.work)
      ⟨pcX, rfl, linkX, (executeRegs (headRegs regsX)).1, fun _ _ => rfl⟩ (by decide) room seenX
      argX byte opcode tap.bits.read (tap.bits.now hV.state.work)
      (tap.bits.away.mono fixed.frame.inside).reads
    have regsY := returnRegs regsX siteY scanningOwn
    have hY := scanKept fixed hV sameY (by decide) (by decide) fun o mem =>
      scanAbove o (List.mem_append_right _ mem)
    have linkedY := world.linked.work fixed.ses hY.state.work
    have moved : readLE y.mem (C.sp + 24#64) 8 = C.data + word (i + j) := by
      rw [sameY.read (Clear.apart (r := (C.sp + 24#64, 8)) fun r mem =>
        spots_apart (sp := C.sp) (os := testSlots) (zs := [(24#64, 8)]) (by decide) r mem _
          List.mem_cons_self), moved, BitVec.add_assoc, X86.Counts.add]
    have firstY := hY.stack.first
    have lastY := hY.stack.last
    rw [BitVec.add_assoc] at lastY
    obtain ⟨namesY, trailY, -⟩ := hY.state.trail
    have scriptY := world.input.now trailY
    have chain := ((path.trans path2).trans path3).trans path4
    obtain ⟨pcY, rY, mY⟩ := y
    obtain ⟨pcE, -, -⟩ := siteY
    dsimp only at *
    subst pcE
    by_cases hit : Script.isOpSuccess (UInt8.ofNat o) = true
    · rw [ite_eq_left hit] at bit verdict
      obtain ⟨z, path5, pcZ, regsZ, memZ⟩ := scanFound linkedY room regsY bit policy firstY lastY
        world.errSome world.errWrite
      simp only [end_start few] at pcZ
      rw [verdict]
      exact ⟨z, chain.trans path5, hY.stored fixed memZ, ⟨pcZ, regsZ⟩,
        memZ ▸ status_read (by decide)⟩
    · rw [ite_eq_right hit] at bit verdict
      obtain ⟨z, path5, pcZ, regsZ, sizeZ, curZ, memZ⟩ := scanOn linkedY room regsY scriptY.object
        scriptY.objectRead scriptY.even scriptY.small bit moved
      rw [count] at fit
      obtain ⟨t, path6, left⟩ := ih (C.code.length - (i + j)) (by omega) (i + j) z rfl (by omega)
        (memZ ▸ hY) ⟨memZ ▸ pcZ, regsZ⟩ (memZ ▸ sizeZ) curZ (memZ ▸ moved)
      refine ⟨t, (chain.trans path5).trans path6, ?_⟩
      rw [verdict, List.drop_drop]
      exact left

/-- The scan from offset 358 follows the reference scan of the whole
tapscript. -/
theorem scanRun (world : ExecuteSetting p H lib S base start C) (tap : TapLinked p H S base)
    (policy : C.flags &&& 524288#64 = 0) {u : State}
    (h : ExecuteStage H S base start C mine k u.mem C.cells out cap rows)
    (site : VerifySite C.main (executeEntry + 358) u) :
    ∃ v, CheckedTrace p u v ∧
      ScanLeft H S base start C mine k out cap rows (OpSuccessScan.scan C.code) v := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.state.work
  obtain ⟨names, trail, listed⟩ := h.state.trail
  have script := world.input.now trail
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨c, path, pcC, regs, size, cur, memC⟩ := scanOpen linked fixed.room hold script.object
    script.objectRead script.even script.small
  have keep : Changes (spots C.sp [(24#64, 8)]) m c.mem := by
    rw [memC]
    exact X86.StackReads.spot .refl _ (by decide)
  have hC := scanKept fixed h keep (by decide) (by decide) (by
    simp only [ExecuteCall.cells, cellSlots, List.map_cons, List.map_nil]
    decide)
  have field : readLE c.mem (C.script + 28#64) 4 = readLE m (C.script + 28#64) 4 :=
    keep.read (Clear.apart (r := (C.script + 28#64, 4)) fun r mem =>
      ((world.input.objectClear _ List.mem_cons_self).mono
        (executeShape.slots (os := [(24#64, 8)]) (by decide) r mem)).mono_right
          (Part.at_ (s := (C.script, 32)) 28#64 4 (by dsimp only; decide)))
  obtain ⟨v, path2, left⟩ := scanLoop world tap policy (C.code.length - 0) 0 c rfl (by omega) hC
    ⟨by rw [field]; exact pcC, regs⟩ (size.trans field.symm) (cur.trans (BitVec.add_zero _).symm)
    (by rw [memC, X86.StackReads.eight]; exact (BitVec.add_zero _).symm)
  exact ⟨v, path.trans path2, left⟩

end BtcLean.Impl.ISA.RV64.CoreTapscript
