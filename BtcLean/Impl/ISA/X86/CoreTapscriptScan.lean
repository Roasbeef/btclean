import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.HeapScriptKeeps
import BtcLean.Impl.ISA.X86.CheckSigReader
import BtcLean.Impl.ISA.X86.CoreTapscriptScanCode
import BtcLean.Impl.ISA.X86.CoreTapscriptScanDone

/-!
  # The OP_SUCCESS scan of x86-64 ExecuteWitnessScript

  The loop of the scan starts at offset 676 with the cursor at byte `k` of
  the tapscript. Each round reads one token with GetScriptOp and tests its
  opcode with IsOpSuccess, until the script ends, a read fails or an
  OP_SUCCESS appears.

  Checked claims:
  * The scan leaves where the reference scan of BIP342 says.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE readLE_store64)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (scan_read)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Witness (executeEntry)
open BtcLean.Script (OpSuccessScan)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {fs guard sp obj data err w first last q : Word} {code : List UInt8}

/-- A run from a state at a known address. -/
private theorem arrive {s : State} {a : Word} {post : State → Prop} (pc : s.pc = a)
    (h : CheckedArrives p ⟨a, s.regs, s.flags, s.mem, s.fsBase⟩ post) :
    ∃ t, CheckedTrace p s t ∧ post t := by
  obtain ⟨pcS, r, f, m, fsS⟩ := s
  dsimp only at pc
  subst pc
  obtain ⟨-, t, path, post⟩ := h
  exact ⟨t, path, post⟩

/-- A call stores only its return address below the frame. -/
private theorem linkNarrow {c : State} {g : Nat → Word} {m : Memory} {pc back : Word}
    (call : Calling sp fs g m pc back c) :
    Changes (spots sp [(18446744073709551608#64, 8)]) m c.mem := by
  rw [call.mem, linkSlot_eq]
  exact storeLE_changes

/-- The return address lies in the written slots. -/
private theorem linkWide {c : State} {g : Nat → Word} {m : Memory} {pc back : Word}
    (call : Calling sp fs g m pc back c) : Changes (spots sp scanSlots) m c.mem := by
  refine (linkNarrow call).parts fun q mem => ?_
  obtain rfl : q = (sp + 18446744073709551608#64, 8) := List.mem_singleton.mp mem
  exact ⟨_, List.mem_cons_self .., Part.offsets (by decide)⟩

/-- A slot of the frame that a call does not touch. -/
private theorem linkRead {c : State} {g : Nat → Word} {m : Memory} {pc back o : Word} {n : Nat}
    (call : Calling sp fs g m pc back c)
    (far : SlotsApart (18446744073709551608#64, 8) (o, n)) :
    readLE c.mem (sp + o) n = readLE m (sp + o) n :=
  (linkNarrow call).read (Clear.apart (r := (sp + o, n)) fun r mem =>
    spots_apart (sp := sp) (os := [(18446744073709551608#64, 8)]) (zs := [(o, n)])
      (by simpa using far) r mem _ List.mem_cons_self)

/-- One read of the reader at byte `k`. -/
private theorem readRound (fixed : ScanRoom p fs sp obj data err code.length) {c : State}
    {g : Nat → Word} {m : Memory} (inside : k ≤ code.length)
    (env : ScanEnv p fs guard sp obj data err w first last code c.mem)
    (df : c.directionFlag = false)
    (call : Calling sp fs g m coreAMD64GetOpBase (executeEntry + 634) c)
    (iter : c.regs 7 = sp + 56#64) (dst : c.regs 2 = sp + 52#64) (null : c.regs 1 = 0)
    (stop : c.regs 6 = data + word code.length)
    (cursor : readLE m (sp + 56#64) 8 = data + word k) :
    ∃ v, CheckedTrace p c v ∧ CallSite sp fs g (executeEntry + 634) v ∧
      Changes (spots sp scanSlots) c.mem v.mem ∧
      Core.ReadResult (code.drop k) (data + word k) (readLE v.mem (sp + 56#64) 8)
        (readLE v.mem (sp + 52#64) 4) (v.regs 0) := by
  have small := env.script.small
  have cursorC : readLE c.mem (sp + 56#64) 8 = data + word k :=
    (linkRead call (by decide)).trans cursor
  have count : (code.drop k).length = code.length - k := List.length_drop
  have endAt : data + word code.length = data + word k + word (code.drop k).length := by
    rw [count, BitVec.add_assoc, Counts.add, Nat.add_sub_cancel' inside]
  have part : Part (data + word k, (code.drop k).length) (data, code.length) := by
    refine Part.at_ (s := (data, code.length)) (word k) _ ?_
    rw [Counts.value (by omega), count]
    exact (Nat.add_sub_cancel' inside).le
  have piece : ShaReply.argument c.mem (data + word k) (word (code.drop k).length) =
      code.drop k := by
    have := slice_part env.script.bytes (q := k) (n := code.length - k) (by omega) (by omega)
    rw [count, this]
    exact List.take_of_length_le (by rw [count])
  exact readTokenAt (it := 56#64) (op := 52#64) (by decide) env.reader call df (by decide)
    fixed.room fixed.tls fixed.away.reads iter dst null (stop.trans endAt) cursorC
    (fixed.bytes.mono_right part).reads (env.script.read.field k _ (by omega)) (by omega) piece

/-- The cells of the frame give the status pointer and the vector ends. -/
private theorem cell {m : Memory} (env : ScanEnv p fs guard sp obj data err w first last code m) :
    readLE m (sp + 24#64) 8 = err ∧ readLE m (sp + 32#64) 4 = w ∧
      readLE m (sp + 64#64) 8 = first ∧ readLE m (sp + 72#64) 8 = last :=
  ⟨env.cells (24#64, 8, err) (by simp [scanCells]), env.cells (32#64, 4, w) (by simp [scanCells]),
    env.cells (64#64, 8, first) (by simp [scanCells]),
    env.cells (72#64, 8, last) (by simp [scanCells])⟩

/-- The loop follows the reference scan of the rest of the script. -/
theorem scanLoop (fixed : ScanRoom p fs sp obj data err code.length) (d : Nat) :
    ∀ (k : Nat) (u : State), code.length - k = d → k ≤ code.length →
      ScanEnv p fs guard sp obj data err w first last code u.mem →
      u.pc = executeEntry + 676 → u.fsBase = fs → u.regs 4 = sp → u.regs 5 = sp + 144#64 →
      u.regs 12 = sp + 52#64 → u.regs 13 = q → u.regs 14 = obj → u.directionFlag = false →
      u.regs 6 = readLE u.mem (obj + 28#64) 4 → u.regs 0 = data + word k →
      readLE u.mem (sp + 56#64) 8 = data + word k →
      ∃ v, CheckedTrace p u v ∧ ScanDone fs sp obj err w first last q u.mem (code.drop k) v := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k u size inside env pc tls top frame op saved script df six cursor iter
    have small := env.script.small
    have fits : data.toNat + code.length < 2 ^ 64 := by
      by_cases none : code.length = 0
      · have := data.isLt
        omega
      · have low := (env.script.read.2 0 (by omega)).1
        have high := (env.script.read.2 (code.length - 1) (by omega)).1
        simp only [BitVec.add_zero] at low
        omega
    obtain ⟨c, path, stage⟩ := arrive pc (scanHead (f := u.flags) (fs := u.fsBase) env.linked
      fixed.room top frame script op env.script.object env.script.objectRead small inside fits six
      cursor)
    by_cases end_ : k = code.length
    · rw [ite_eq_left end_] at stage
      obtain ⟨pcC, tlsC, keptC, memC⟩ := stage
      refine ⟨c, path, tlsC.trans tls, path.direction.trans df, (keptC 4 (by decide)).trans top,
        (keptC 5 (by decide)).trans frame, (keptC 13 (by decide)).trans saved, u.mem, .refl, ?_⟩
      rw [end_, List.drop_length, OpSuccessScan.scan]
      exact ⟨pcC, (keptC 12 (by decide)).trans op, (keptC 14 (by decide)).trans script, memC⟩
    rw [ite_eq_right end_, tls] at stage
    obtain ⟨call, it, dst, null, stop⟩ := stage
    have envC := env.keep fixed path (linkWide call)
    obtain ⟨v, path2, site, same, result⟩ := readRound fixed inside envC
      (path.direction.trans df) call it dst null stop iter
    have envV := env.keep fixed (path.trans path2) ((linkWide call).trans same)
    have some : code.drop k ≠ [] := by
      intro none
      have := congrArg List.length none
      rw [List.length_drop, List.length_nil] at this
      omega
    obtain ⟨status, flags, low, high⟩ := cell envV
    have v5 : v.regs 5 = sp + 144#64 := by rw [site.kept 5 (by decide), put_apply]; exact frame
    have v12 : v.regs 12 = sp + 52#64 := by rw [site.kept 12 (by decide), put_apply]; exact op
    have v13 : v.regs 13 = q := by rw [site.kept 13 (by decide), put_apply]; exact saved
    have v14 : v.regs 14 = obj := by rw [site.kept 14 (by decide), put_apply]; exact script
    rcases scan_read result some with ⟨zero, verdict⟩ | ⟨one, o, j, byte, opcode, pos, fit, moved,
      verdict⟩
    · obtain ⟨x, path3, stage⟩ := arrive site.pc (scanRead (f := v.flags) (fs := v.fsBase)
        envV.linked fixed.room site.top v5 v12 (.inl zero) status fixed.some fixed.own)
      rw [ite_eq_left zero, site.tls] at stage
      obtain ⟨pcX, tlsX, r15, r12, r14, keptX, memX⟩ := stage
      refine ⟨x, (path.trans path2).trans path3, tlsX, path3.direction.trans site.direction,
        (keptX 4 (by decide)).trans site.top, (keptX 5 (by decide)).trans v5,
        (keptX 13 (by decide)).trans v13, v.mem, (linkWide call).trans same, ?_⟩
      rw [verdict]
      exact ⟨pcX, r15, r12.trans high, r14.trans low, memX⟩
    obtain ⟨x, path3, stage⟩ := arrive site.pc (scanRead (f := v.flags) (fs := v.fsBase)
      envV.linked fixed.room site.top v5 v12 (.inr one) status fixed.some fixed.own)
    have nonzero : ¬v.regs 0 = 0 := by rw [one]; decide
    rw [ite_eq_right nonzero, site.tls] at stage
    obtain ⟨call2, arg⟩ := stage
    have before : Changes (spots sp scanSlots) u.mem x.mem :=
      ((linkWide call).trans same).trans (linkWide call2)
    have env2 := env.keep fixed ((path.trans path2).trans path3) before
    have read2 : readLE x.mem (sp + 52#64) 4 = word o := (linkRead call2 (by decide)).trans opcode
    obtain ⟨y, path4, site2, same2, bit⟩ := isOpSuccess env2.test call2
      (path3.direction.trans site.direction) (by decide) fixed.room fixed.tls fixed.away.reads arg
      (fixed.room.load 52#64 4 (by decide)) byte read2
    have wide2 : Changes (spots sp scanSlots) x.mem y.mem := same2.parts fun q mem => by
      obtain rfl : q = (sp + 18446744073709551584#64, 32) := List.mem_singleton.mp mem
      exact ⟨_, List.mem_cons_self .., Part.offsets (by decide)⟩
    have chain := before.trans wide2
    have envY := env.keep fixed (((path.trans path2).trans path3).trans path4) chain
    obtain ⟨status2, flags2, low2, high2⟩ := cell envY
    have y5 : y.regs 5 = sp + 144#64 := by
      rw [site2.kept 5 (by decide), put_apply, put_apply]
      exact v5
    have y12 : y.regs 12 = sp + 52#64 := by
      rw [site2.kept 12 (by decide), put_apply, put_apply]
      exact v12
    have y13 : y.regs 13 = q := by
      rw [site2.kept 13 (by decide), put_apply, put_apply]
      exact v13
    have y14 : y.regs 14 = obj := by
      rw [site2.kept 14 (by decide), put_apply, put_apply]
      exact v14
    have dfY := path4.direction.trans (path3.direction.trans site.direction)
    by_cases hit : Script.isOpSuccess (UInt8.ofNat o) = true
    · rw [ite_eq_left hit] at bit verdict
      obtain ⟨z, path5, tlsZ, r12, r14, keptZ, stop⟩ := arrive site2.pc (scanFound
        (f := y.flags) (fs := y.fsBase) envY.linked fixed.room site2.top y5 bit status2 fixed.some
        fixed.own flags2)
      refine ⟨z, (((path.trans path2).trans path3).trans path4).trans path5,
        tlsZ.trans site2.tls, path5.direction.trans dfY, (keptZ 4 (by decide)).trans site2.top,
        (keptZ 5 (by decide)).trans y5, (keptZ 13 (by decide)).trans y13, y.mem, chain, ?_⟩
      rw [verdict]
      exact ⟨r12.trans high2, r14.trans low2, stop⟩
    · rw [ite_eq_right hit] at bit verdict
      obtain ⟨z, path5, pcZ, tlsZ, r0, r6, keptZ, memZ⟩ := arrive site2.pc (scanOn
        (f := y.flags) (fs := y.fsBase) envY.linked fixed.room site2.top y5 y14
        env.script.objectRead bit)
      have cur : readLE y.mem (sp + 56#64) 8 = data + word (k + j) := by
        rw [same2.read (Clear.apart (r := (sp + 56#64, 8)) fun r mem =>
          spots_apart (sp := sp) (os := testSlots) (zs := [(56#64, 8)]) (by decide) r mem _
            List.mem_cons_self), linkRead (o := 56#64) (n := 8) call2 (by decide), moved,
          BitVec.add_assoc, Counts.add]
      rw [List.length_drop] at fit
      have envZ : ScanEnv p fs guard sp obj data err w first last code z.mem := memZ ▸ envY
      obtain ⟨t, path6, done⟩ := ih (code.length - (k + j)) (by omega) (k + j) z rfl (by omega)
        envZ pcZ (tlsZ.trans site2.tls) ((keptZ 4 (by decide)).trans site2.top)
        ((keptZ 5 (by decide)).trans y5) ((keptZ 12 (by decide)).trans y12)
        ((keptZ 13 (by decide)).trans y13) ((keptZ 14 (by decide)).trans y14)
        (path5.direction.trans dfY) (by rw [memZ]; exact r6) (r0.trans cur)
        (by rw [memZ]; exact cur)
      refine ⟨t, ((((path.trans path2).trans path3).trans path4).trans path5).trans path6, ?_⟩
      have eq : OpSuccessScan.scan (code.drop k) = OpSuccessScan.scan (code.drop (k + j)) := by
        rw [verdict, List.drop_drop]
      have := done.before (memZ ▸ chain)
      unfold ScanDone at this ⊢
      rw [eq]
      exact this

/-- The scan from offset 574 follows the reference scan of the whole tapscript. -/
theorem scanRun (fixed : ScanRoom p fs sp obj data err code.length) {u : State}
    (env : ScanEnv p fs guard sp obj data err w first last code u.mem)
    (pc : u.pc = executeEntry + 574) (tls : u.fsBase = fs) (top : u.regs 4 = sp)
    (frame : u.regs 5 = sp + 144#64) (saved : u.regs 13 = q) (script : u.regs 14 = obj)
    (df : u.directionFlag = false) :
    ∃ v, CheckedTrace p u v ∧ ScanDone fs sp obj err w first last q u.mem code v := by
  obtain ⟨c, path, pcC, tlsC, r0, r6, r12, keptC, memC⟩ := arrive pc (scanOpen (f := u.flags)
    (fs := u.fsBase) env.linked fixed.room frame script env.script.object env.script.objectRead
    env.script.small)
  have first : Changes (spots sp scanSlots) u.mem c.mem := by
    rw [memC]
    refine storeLE_changes.parts fun q mem => ?_
    obtain rfl : q = (sp + 56#64, 8) := List.mem_singleton.mp mem
    exact ⟨(sp + 56#64, 8), by simp [spots, scanSlots],
      Part.offsets (o := 56#64) (b := 56#64) (k := 8) (by decide)⟩
  have cursor : readLE c.mem (sp + 56#64) 8 = data + word 0 := by
    rw [memC, BitVec.add_zero]
    exact readLE_store64 ..
  have far : Apart (sp + 56#64, 8) (obj + 28#64, 4) :=
    (fixed.object.mono (scanSlots_part _ (by simp [spots, scanSlots]))).mono_right
      (Part.at_ (s := (obj, 32)) 28#64 4 (by dsimp only; decide))
  have size : c.regs 6 = readLE c.mem (obj + 28#64) 4 := by
    rw [r6, memC]
    exact (storeLE_changes.read (Clear.apart (r := (obj + 28#64, 4)) fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact far)).symm
  obtain ⟨v, path2, done⟩ := scanLoop fixed (code.length - 0) 0 c rfl (by omega)
    (env.keep fixed path first) pcC (tlsC.trans tls) ((keptC 4 (by decide)).trans top)
    ((keptC 5 (by decide)).trans frame) r12 ((keptC 13 (by decide)).trans saved)
    ((keptC 14 (by decide)).trans script) (path.direction.trans df)
    size r0 cursor
  exact ⟨v, path.trans path2, by simpa using done.before first⟩

end BtcLean.Impl.ISA.X86.CoreTapscript
