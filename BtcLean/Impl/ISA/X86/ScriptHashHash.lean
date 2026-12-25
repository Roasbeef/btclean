import BtcLean.Impl.ISA.X86.ScriptHashLeave
import BtcLean.Impl.ISA.X86.ScriptHashTestCode

/-!
  # From the locking script to the redeem script on x86-64

  Checked claims:
  * Neither test changes the two stacks, and the test for a script hash has
    the reference answer.
  * If the locking script is a script hash, VerifyScript goes on with the
    push-only test.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs out out' back pc : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k cap cap' : Nat} {rows rows' : List StackRow}
  {vals : List (Word × Nat × Word)} {g : Nat → Word} {u : State} {post : State → Prop}

/-- A slot that is not in the last 8 bytes below the frame starts before them. -/
private theorem before {x : Nat} (lt : x < 2 ^ 64)
    (two : 8 ≤ (2 ^ 64 - 18446744073709551608 % 2 ^ 64 + x) % 2 ^ 64) : x < 2 ^ 64 - 8 := by
  omega

/-- If it is not in the scratch space either, it ends before that. -/
private theorem behind {x n : Nat} (early : x < 2 ^ 64 - 8)
    (one : 4096 ≤ (2 ^ 64 - 18446744073709547512 % 2 ^ 64 + x) % 2 ^ 64)
    (one' : n ≤ (2 ^ 64 - x + 18446744073709547512 % 2 ^ 64) % 2 ^ 64) :
    x + n ≤ 2 ^ 64 - 4104 := by
  omega

/-- Such a slot is apart from every small range at the end. -/
private theorem ending {x y k n : Nat} (low : x + k ≤ 2 ^ 64 - 4104) (small : n ≤ 4096)
    (lt : y < 2 ^ 64) (place : y + n = 2 ^ 64) :
    n ≤ (2 ^ 64 - y + x) % 2 ^ 64 ∧ k ≤ (2 ^ 64 - x + y) % 2 ^ 64 := by
  obtain rfl : y = 2 ^ 64 - n := by omega
  constructor
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show 2 ^ 64 - x + (2 ^ 64 - n) = 2 ^ 64 + (2 ^ 64 - x - n) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- The variables lie above every small callee frame. -/
theorem Above.below (above : Above vals) {o : Word} {n : Nat} (place : o.toNat + n = 2 ^ 64)
    (small : n ≤ 4096) : ∀ z ∈ cellSlots vals, SlotsApart (o, n) z := by
  intro z mem
  obtain ⟨one, two, -⟩ := above z mem
  dsimp only [SlotsApart] at one two ⊢
  rw [BitVec.toNat_sub, BitVec.toNat_sub] at one two ⊢
  rw [BitVec.toNat_ofNat] at one two
  exact ending (behind (before z.1.isLt two.1) one.1 one.2) small o.isLt place

/-- The return link of a call keeps the state. -/
theorem VerifyStage.link
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start fs R) (above : Above vals) {pc : Word}
    (call : Calling R.sp fs g m pc back u) :
    VerifyStage H S base start R mine k u.mem vals out cap rows out' cap' rows' temp :=
  h.resume (rs := []) (os := [(18446744073709551608#64, 8)]) fixed
    (.changes (linkChanges call) fun r mem => h.work.owned ⟨S, List.mem_cons_self,
      (R.slots (os := [(18446744073709551608#64, 8)]) (by decide) r mem).trans
        fixed.frame.inside⟩) (by simp) (by decide) (by decide)
    (h.state.call fixed call above.link fun z mem => (above z mem).2.2)

/-- A leaf function that uses only its small frame. -/
theorem VerifyStage.leaf
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start fs R) (above : Above vals) {o : Word} {n : Nat}
    (place : o.toNat + n = 2 ^ 64) (small : n ≤ 4096) (keep : Changes [(R.sp + o, n)] m heap) :
    VerifyStage H S base start R mine k heap vals out cap rows out' cap' rows' temp := by
  have fit : (o + 68560#64).toNat + n ≤ 69328 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have vectors : Above [(112#64, 24, 0), (144#64, 24, 0)] := by
    intro z mem
    simp only [cellSlots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl <;> decide
  exact h.changes (os := [(o, n)]) fixed keep
    (List.forall_mem_singleton.mpr fun z mem => vectors.below place small z mem)
    (List.forall_mem_singleton.mpr fit) (h.cells.changes keep (spots_apart (os := [(o, n)])
      (List.forall_mem_singleton.mpr (above.below place small))))

/-- The variables after the copy of the stack. -/
def mainCells (R : VerifyCall) : List (Word × Nat × Word) :=
  (24#64, 4, 1) :: (56#64, 8, R.lock) :: R.cells

/-- The variables after the test for a witness program. -/
def testCells (R : VerifyCall) : List (Word × Nat × Word) :=
  (8#64, 1, 0) :: (32#64, 4, witnessFlag R.flags) :: (176#64, 8, 0) :: (56#64, 8, R.lock) ::
    R.cells

/-- The slots of the variables that never change. -/
theorem cells_slots : cellSlots R.cells = [((696#64 : Word), 8), (712#64, 8), (720#64, 8),
    (728#64, 8), (736#64, 8), (744#64, 8), (752#64, 8), (760#64, 8), (48#64, 8), (64#64, 8),
    (72#64, 8), (80#64, 8), (88#64, 4)] := rfl

/-- They lie above the scratch space. -/
theorem mainAbove : Above (mainCells R) := by
  have slots : cellSlots (mainCells R) = (24#64, 4) :: (56#64, 8) :: cellSlots R.cells := rfl
  unfold Above
  rw [slots, cells_slots]
  decide

/-- So do these. -/
theorem testAbove : Above (testCells R) := by
  have slots : cellSlots (testCells R) = (8#64, 1) :: (32#64, 4) :: (176#64, 8) :: (56#64, 8) ::
    cellSlots R.cells := rfl
  unfold Above
  rw [slots, cells_slots]
  decide

/-- The variables during the tests. -/
private abbrev flagCells (R : VerifyCall) : List (Word × Nat × Word) :=
  (32#64, 4, witnessFlag R.flags) :: (176#64, 8, 0) :: mainCells R

/-- Their slots. -/
private theorem flag_slots : cellSlots (flagCells R) = (32#64, 4) :: (176#64, 8) :: (24#64, 4) ::
    (56#64, 8) :: cellSlots R.cells := rfl

/-- They lie above the scratch space. -/
private theorem flagAbove : Above (flagCells R) := by
  unfold Above
  rw [flag_slots, cells_slots]
  decide

/-- The registers and the result so far. -/
def RunSite (fs : Word) (R : VerifyCall) (pc : Word) (v : State) : Prop :=
  VerifySite fs R pc v ∧ (v.regs 12).truncate 8 = 1#8

/-- The place for the program pointer is a variable of its own. -/
theorem pointerAbove {w : Word} (above : Above vals) :
    Above ((16#64, 8, w) :: vals) := by
  intro z mem
  rcases List.mem_cons.mp mem with rfl | mem
  · dsimp only
    decide
  · exact above z mem

/-- What a leaf function with a small frame needs to know about its call. -/
theorem VerifyStage.leafReady
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start fs R)
    (call : Calling R.sp fs g heap pc back u) (same : u.mem = m) {o : Word} {n : Nat}
    (place : o.toNat + n = 2 ^ 64) (even : n % 16 = 0) (pos : 8 ≤ n) (small : n ≤ 4096) :
    StackRoom p 0 n 0 (R.sp + o) ∧ u.regs 4 = R.sp + o + BitVec.ofNat 64 (n - 8) ∧
      readLE m (R.sp + o + BitVec.ofNat 64 (n - 8)) 8 = back ∧
      Apart (R.sp + o, n) (fs + 40#64, 8) ∧ readLE m (fs + 40#64) 8 = R.guard ∧
      R.sp + o + BitVec.ofNat 64 n = R.sp ∧ Part (R.sp + o, n) R.range := by
  have fit : (o + 68560#64).toNat + n ≤ 69328 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have full : R.sp + o + BitVec.ofNat 64 n = R.sp := by
    rw [BitVec.add_assoc, show o + BitVec.ofNat 64 n = 0#64 by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), place]
      rfl]
    exact BitVec.add_zero _
  have link : R.sp + o + BitVec.ofNat 64 (n - 8) = R.sp - 8 := by
    rw [BitVec.eq_sub_iff_add_eq, BitVec.add_assoc]
    refine Eq.trans (congrArg (R.sp + o + ·) ?_) full
    rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, Nat.sub_add_cancel pos]
  have frame := fixed.frame.callee (inner := R.sp + o) (taken := n) (low := 0) full.symm even
    (by omega) (by decide)
  have slot := R.slot o n fit
  have ret := call.link
  rw [call.top, ← link, same] at ret
  exact ⟨frame.room fixed.ses (by omega), call.top.trans link.symm, ret,
    fixed.ses.away.mono (slot.trans fixed.frame.inside),
    (fixed.ses.canary h.work).trans fixed.guard, full, slot⟩

/-- What the two test functions need to know about their call. -/
private theorem testReady (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (call : Calling R.sp fs g heap pc back u) (same : u.mem = m) {o : Word} {n : Nat}
    (place : o.toNat + n = 2 ^ 64) (even : n % 16 = 0) (pos : 8 ≤ n) (small : n ≤ 4096) :
    StackRoom p 0 n 0 (R.sp + o) ∧ u.regs 4 = R.sp + o + BitVec.ofNat 64 (n - 8) ∧
      readLE m (R.sp + o + BitVec.ofNat 64 (n - 8)) 8 = back ∧
      Apart (R.sp + o, n) (fs + 40#64, 8) ∧ Apart (R.sp + o, n) (R.lock, 32) ∧
      Apart (R.sp + o, n) (R.lockData, R.lockCode.length) ∧
      ScriptAt p m R.lock R.lockData R.lockCode ∧ readLE m (fs + 40#64) 8 = R.guard ∧
      R.sp + o + BitVec.ofNat 64 n = R.sp := by
  obtain ⟨room, top, link, away, canary, full, slot⟩ := h.leafReady fixed call same place even pos
    small
  have ranges : R.range ∈ R.ranges := by simp [VerifyCall.ranges]
  obtain ⟨news, trail, -⟩ := h.trail
  exact ⟨room, top, link, away, (fixed.lock.objectClear _ ranges).mono slot,
    (fixed.lock.clear _ ranges).mono slot, fixed.lock.now trail, canary, full⟩

/-- The common part of both paths to the test for a script hash. -/
private theorem hadStage
    (h : VerifyStage H S base start R mine k m (flagCells R) out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start fs R) :
    VerifyStage H S base start R mine k (storeLE 1 m (R.sp + 8#64) 0) (testCells R) out cap rows
      out' cap' rows' temp :=
  (h.put fixed 8#64 1 (fun m a => StackReads.one ..) (by decide) (by decide) (by
    rw [flag_slots, cells_slots]
    decide)).forget (by simp [testCells, mainCells]; tauto)

/-- The locking script is not a witness program. -/
theorem afterProgram (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (mainCells R) out cap rows out' cap' rows' temp)
    (site : RunSite fs R (verifyEntry + 950) u)
    (none : witnessFlag R.flags ≠ 0 → Script.witnessProgram? R.lockCode = none)
    (next : ∀ v, RunSite fs R (verifyEntry + 1465) v →
      VerifyStage H S base start R mine k v.mem (testCells R) out cap rows out' cap' rows' temp →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨⟨pcE, tls, df, top, frame, r15⟩, r12⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, ⟨k4, k5, k15⟩, k12, keep, cells⟩ := testStart (f := f)
    (fs := fsU) (fixed.linked.work fixed.ses h.work) room frame
    (h.cells (88#64, 4, R.flags) (by simp [mainCells, VerifyCall.cells]))
    (h.cells _ List.mem_cons_self)
  have kept := h.cells.changes keep (spots_apart (by
    have slots : cellSlots (mainCells R) = (24#64, 4) :: (56#64, 8) :: cellSlots R.cells := rfl
    rw [slots, cells_slots]
    decide))
  have h1 := h.changes (news := flagCells R) fixed keep (by decide) (by decide)
    fun v mem => (List.mem_append.mp (show v ∈ [(32#64, 4, witnessFlag R.flags),
      (176#64, 8, 0)] ++ mainCells R from mem)).elim (cells v) (kept v)
  have dfT := path.direction.trans df
  refine .code path ?_
  have reached (v : State) (pc : v.pc = verifyEntry + 1465) (tls : v.fsBase = fsU)
      (df : v.directionFlag = false) (r4 : v.regs 4 = R.sp) (r5 : v.regs 5 = R.sp + 752#64)
      (r15 : v.regs 15 = R.err) (r12 : (v.regs 12).truncate 8 = 1#8) {m : Memory}
      (h : VerifyStage H S base start R mine k m (flagCells R) out cap rows out' cap' rows' temp)
      (same : v.mem = storeLE 1 m (R.sp + 8#64) 0) : Served p lib post v :=
    next v ⟨⟨pc, tls, df, r4, r5, r15⟩, r12⟩ (same.symm ▸ hadStage h fixed)
  obtain ⟨pcV, r', f', m', fsV⟩ := t
  dsimp only at *
  subst tlsT
  by_cases off : witnessFlag R.flags = 0
  · simp only [off, ↓reduceIte] at pcT
    subst pcT
    obtain ⟨-, w, path', pcW, tlsW, ⟨w4, w5, w15⟩, w12, same⟩ := testPlain (f := f') (fs := fsV)
      (fixed.linked.work fixed.ses h1.work) room (k5.trans frame)
    exact .code path' (reached w pcW tlsW (path'.direction.trans dfT) (w4.trans (k4.trans top))
      (w5.trans (k5.trans frame)) (w15.trans (k15.trans r15)) (lowByte_eq (w12.trans k12) r12) h1
        same)
  · simp only [off, ↓reduceIte] at pcT
    subst pcT
    obtain ⟨-, c, path', call, r7⟩ := programCall (f := f') (fs := fsV)
      (fixed.linked.work fixed.ses h1.work) room (k4.trans top) (k5.trans frame)
      (h1.cells (56#64, 8, R.lock) (by simp [mainCells]))
    have h2 := h1.put fixed 16#64 8 (fun m a => StackReads.eight ..) (w := R.sp + 176#64)
      (by decide) (by decide) (by
        rw [flag_slots, cells_slots]
        decide)
    have h3 := h2.link fixed (pointerAbove flagAbove) call
    obtain ⟨room', top', link, away, objApart, clear, own, canary, full⟩ := testReady fixed h3
      call rfl (o := 18446744073709551536#64) (n := 80) (by decide) (by decide) (by decide)
      (by decide)
    have kept' := call.kept
    have dfC := path'.direction.trans dfT
    obtain ⟨pcC, rC, fC, mC, fsC⟩ := c
    obtain ⟨pcE, tlsC, -, -, -⟩ := call
    dsimp only at *
    subst pcE tlsC
    obtain ⟨-, w, path2, pcW, tlsW, topW, keptW, valueW, keepW⟩ := programFalse (f := fC)
      (fixed.linked.work fixed.ses h3.work) room' top' r7 fixed.ses.tls away canary link
      (by decide) own objApart clear (none off)
    have h4 := (h3.leaf fixed (pointerAbove flagAbove) (by decide) (by decide) keepW).forget
      (news := flagCells R) fun v mem => List.mem_cons_of_mem _ mem
    rw [calleeSaved_all] at keptW kept'
    obtain ⟨w3, w5, w12, w13, w14, w15⟩ := keptW
    obtain ⟨c3, c5, c12, c13, c14, c15⟩ := kept'
    have dfW := path2.direction.trans dfC
    have r5W := w5.trans (c5.trans (k5.trans frame))
    obtain ⟨pcX, rW, fW, mW, fsW⟩ := w
    dsimp only at *
    subst pcW tlsW
    obtain ⟨-, x, path3, pcX, tlsX, ⟨x4, x5, x15⟩, x12, same⟩ := programReturn (f := fW)
      (fs := fsW) (fixed.linked.work fixed.ses h4.work) room r5W valueW
      (h4.cells (24#64, 4, 1) (by simp [mainCells]))
    exact .code (path'.trans (path2.trans path3)) (reached x pcX tlsX
      (path3.direction.trans dfW) (x4.trans (topW.trans full)) (x5.trans r5W)
      (x15.trans (w15.trans (c15.trans (k15.trans r15))))
      (lowByte_eq (x12.trans (w12.trans (c12.trans k12))) r12) h4 same)

/-- The test for a script hash has the reference answer. -/
theorem afterTest (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (testCells R) out cap rows out' cap' rows' temp)
    (site : RunSite fs R (verifyEntry + 1465) u)
    (next : ∀ v, RunSite fs R (verifyEntry + 1491) v →
      (v.regs 0).truncate 8 =
        (if Script.isPayToScriptHash R.lockCode then (1 : BitVec 8) else 0) →
      VerifyStage H S base start R mine k v.mem (testCells R) out cap rows out' cap' rows' temp →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨⟨pcE, tls, df, top, frame, r15⟩, r12⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, c, path, call, r7⟩ := hashCall (f := f) (fs := fsU)
    (fixed.linked.work fixed.ses h.work) room top frame
    (h.cells (56#64, 8, R.lock) (by simp [testCells]))
  have h2 := h.put fixed 16#64 8 (fun m a => StackReads.eight ..) (w := R.sp + 176#64)
    (by decide) (by decide) (by
      have slots : cellSlots (testCells R) = (8#64, 1) :: (32#64, 4) :: (176#64, 8) ::
        (56#64, 8) :: cellSlots R.cells := rfl
      rw [slots, cells_slots]
      decide)
  have h3 := h2.link fixed (pointerAbove testAbove) call
  obtain ⟨room', top', link, away, objApart, clear, own, canary, full⟩ := testReady fixed h3
    call rfl (o := 18446744073709551584#64) (n := 32) (by decide) (by decide) (by decide)
    (by decide)
  have kept' := call.kept
  have dfC := path.direction.trans df
  obtain ⟨pcC, rC, fC, mC, fsC⟩ := c
  obtain ⟨pcE, tlsC, -, -, -⟩ := call
  dsimp only at *
  subst pcE tlsC
  obtain ⟨-, w, path2, pcW, tlsW, topW, keptW, valueW, keepW⟩ := hashTest (f := fC)
    (fixed.linked.work fixed.ses h3.work) room' top' r7 fixed.ses.tls away canary link
    (by decide) own objApart clear
  have h4 := (h3.leaf fixed (pointerAbove testAbove) (by decide) (by decide) keepW).forget
    (news := testCells R) fun v mem => List.mem_cons_of_mem _ mem
  rw [calleeSaved_all] at keptW kept'
  obtain ⟨w3, w5, w12, w13, w14, w15⟩ := keptW
  obtain ⟨c3, c5, c12, c13, c14, c15⟩ := kept'
  have dfW := path2.direction.trans dfC
  exact .code (path.trans path2) (next w ⟨⟨pcW, tlsW, dfW, topW.trans full,
    w5.trans (c5.trans frame), w15.trans (c15.trans r15)⟩, lowByte_eq (w12.trans c12) r12⟩ valueW
    h4)

/-- The locking script is a script hash. -/
theorem afterHash (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (testCells R) out cap rows out' cap' rows' temp)
    (site : RunSite fs R (verifyEntry + 1465) u)
    (hash : Script.isPayToScriptHash R.lockCode = true)
    (next : ∀ v, RunSite fs R (verifyEntry + 2104) v →
      VerifyStage H S base start R mine k v.mem (testCells R) out cap rows out' cap' rows' temp →
      Served p lib post v) : Served p lib post u := by
  refine afterTest fixed h site fun w site value h => ?_
  rw [hash, ite_eq_left rfl] at value
  obtain ⟨pc, r, f, m, fsU⟩ := w
  obtain ⟨⟨pcE, tls, df, r4, r5, r15⟩, r12⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, x, path, pcX, tlsX, regs, same⟩ := hashReturn (f := f) (fs := fsU)
    (fixed.linked.work fixed.ses h.work) value
  exact .code path (next x ⟨⟨pcX, tlsX, path.direction.trans df, (regs 4).trans r4,
    (regs 5).trans r5, (regs 15).trans r15⟩, lowByte_eq (regs 12) r12⟩ (same.symm ▸ h))

end BtcLean.Impl.ISA.X86.ScriptHash
