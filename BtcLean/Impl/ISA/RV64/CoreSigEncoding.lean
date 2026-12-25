import BtcLean.Impl.ISA.RV64.CoreNested
import BtcLean.Impl.ISA.RV64.CoreStackFrame
import BtcLean.Impl.ISA.RV64.CoreStrictDer
import BtcLean.Impl.ISA.Spend.KeyHashEncodingError
import BtcLean.Impl.ISA.X86.EvalConsensusMask
import BtcLean.Impl.ISA.X86.EvalStrictPredicate

/-!
  # The signature encoding rule for any operand on RV64

  CheckSignatureEncoding accepts an empty signature. With DERSIG it asks
  IsValidSignatureEncoding about any other. Consensus never sets the
  policy flags that would add more tests.

  Checked claims:
  * The function returns one exactly if the encoding rule passes.
  * Otherwise it returns zero and stores SIG_DER.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open CoreSha (saved)
open StackBlock (spots)
open X86 (Slots Counts.value Counts.add Counts.same StackReads.foreign StackReads.foreignTop)
open X86.Eval.Strict (octet)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {mine : List (Word × Nat)} {k : Nat} {r g : Nat → Word} {u : State}
  {sp cell vec ptr err back guard : Word} {flags : Script.Flags} {sig : List UInt8}

/-- The linked address of CheckSignatureEncoding. -/
abbrev sigRule : Word := coreRV64CheckSignatureEncodingBase

/-- The words that the epilogue reads. -/
private def sigSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(24, guard), (32, g 22), (40, g 21), (48, g 20), (56, g 19), (64, g 18), (72, g 9), (80, g 8),
    (88, back)]

/-- What the function keeps for its epilogue. -/
private structure SigLive (p : Permissions) (g : Nat → Word) (sp cell guard back : Word)
    (t : State) : Prop where
  /-- The guard can be tested. -/
  seen : GuardSeen p t.mem (sp - BitVec.ofNat 64 4096) 4192 cell guard
  /-- The saved words are in the frame. -/
  slots : Slots t.mem sp (sigSaved g guard back)
  /-- The stack pointer, the guard's address and the untouched registers. -/
  regs : t.regs 2 = sp ∧ t.regs 3 = g 3 ∧ t.regs 4 = g 4 ∧ t.regs 19 = cell ∧ t.regs 23 = g 23 ∧
    t.regs 24 = g 24 ∧ t.regs 25 = g 25 ∧ t.regs 26 = g 26 ∧ t.regs 27 = g 27

/-- Steps that leave the memory and these registers alone. -/
private theorem SigLive.same {t v : State} (h : SigLive p g sp cell guard back t)
    (mem : v.mem = t.mem) (same : ∀ j ∈ [2, 3, 4, 19, 23, 24, 25, 26, 27], v.regs j = t.regs j) :
    SigLive p g sp cell guard back v := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at same
  exact ⟨mem ▸ h.seen, mem ▸ h.slots, by simp only [same]; exact h.regs⟩

/-- The table entry of the stack guard, relative to the function. -/
private theorem sigGuard : coreRV64CheckSignatureEncodingBase + 7061726#64 = guardSlot := by
  decide

/-- What the flag tests of this function see. -/
private theorem sigMasks (flags : Script.Flags) :
    X86.Eval.Consensus.argument flags &&& 14#64 = (if flags.derSig then 4#64 else 0#64) ∧
    X86.Eval.Consensus.argument flags &&& 8#64 = 0#64 ∧
    X86.Eval.Consensus.argument flags &&& 2#64 = 0#64 := by
  cases flags
  decide +revert +kernel

/-- The prologue leads to the exit or to the strict test. -/
private theorem sigEnter (linked : Linked p m) (room : Room p 4096 96 0 sp)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 4096) 4192 cell guard)
    (top : r 2 = sp + 96#64) (kept : ∀ j ∈ saved, r j = g j) (link : r 1 = back)
    (one : r 10 = vec) (mask : r 11 = X86.Eval.Consensus.argument flags) (status : r 12 = err)
    (access : Span p.readable vec 16) (align : vec.toNat % 8 = 0)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4096) 4192 vec 16)
    (first : readLE m vec 8 = ptr) (last : readLE m (vec + 8#64) 8 = ptr + word sig.length)
    (small : sig.length < 2 ^ 31) :
    CheckedArrives p ⟨sigRule + 0, r, m⟩ (fun t =>
      Changes (spots sp [(24, 72)]) m t.mem ∧ Slots t.mem sp (sigSaved g guard back) ∧
      t.regs 2 = sp ∧ t.regs 3 = g 3 ∧ t.regs 4 = g 4 ∧ t.regs 19 = cell ∧
      (∀ j ∈ [23, 24, 25, 26, 27], t.regs j = g j) ∧
      if sig = [] ∨ flags.derSig = false then t.pc = sigRule + 104
      else t.pc = strictDer ∧ t.regs 1 = sigRule + 146 ∧
        t.regs 10 = ptr ∧ t.regs 11 = ptr + word sig.length ∧
        t.regs 8 = X86.Eval.Consensus.argument flags ∧ t.regs 18 = err) := by
  have ex := (linked .sigEncoding).2
  replace linked := (linked .sigEncoding).1
  simp only [Code.base, Code.image] at linked ex
  rw [saved_all] at kept
  have s1 := seen.slotRead
  have s2 := seen.read
  have a0 := first_access access align 8 (by decide) (by decide)
  have a8 := field_access access align 8#64 8 (by decide) (by decide)
  have g8 := gap.field 8 8 (by decide)
  have g0 : DisjointRead (sp - BitVec.ofNat 64 4096) 4192 vec 8 := fun i lt => gap i (by omega)
  obtain ⟨m14, m8, m2⟩ := sigMasks flags
  have ends : (ptr == ptr + word sig.length) = decide (sig = []) := by
    have := same_place ptr (i := 0) (j := sig.length) (by decide) (by omega)
    rw [show ptr + word 0 = ptr from BitVec.add_zero ptr] at this
    rw [this, decide_eq_decide, eq_comm, List.length_eq_zero_iff]
  by_cases empty : sig = []
  · rw [decide_eq_true empty] at ends
    rv_steps 10 linked ex room [top, sigGuard, one, first, last, link, seen.slot, seen.value,
      StackReads.foreign seen.slotGap, StackReads.foreign seen.gap, StackReads.foreign g8,
      StackReads.foreign g0, ends] 104
    refine ⟨_, .refl, ?_, ?_, rfl, kept.1, kept.2.1, rfl, by simp [put_apply, kept], ?_⟩
    · rv_spots
    · simp only [Slots, sigSaved, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> rv_norm [kept, link]
    · rw [ite_eq_left (.inl empty)]
  rw [decide_eq_false empty] at ends
  cases der : flags.derSig
  · rw [der] at m14
    rv_steps 13 linked ex room [top, sigGuard, one, first, last, link, seen.slot, seen.value,
      StackReads.foreign seen.slotGap, StackReads.foreign seen.gap, StackReads.foreign g8,
      StackReads.foreign g0, ends, mask, m14, m8, m2, beq_self_eq_true, bne_self_eq_false] 104
    refine ⟨_, .refl, ?_, ?_, rfl, kept.1, kept.2.1, rfl, by simp [put_apply, kept], ?_⟩
    · rv_spots
    · simp only [Slots, sigSaved, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> rv_norm [kept, link]
    · rw [ite_eq_left (.inr trivial)]
  · rw [der] at m14
    rv_steps 12 linked ex room [top, sigGuard, one, first, last, link, seen.slot, seen.value,
      StackReads.foreign seen.slotGap, StackReads.foreign seen.gap, StackReads.foreign g8,
      StackReads.foreign g0, ends, mask, m14, m8, m2, show (4#64 != 0#64) = true from by decide]
    refine ⟨_, .refl, ?_, ?_, rfl, kept.1, kept.2.1, rfl, by simp [put_apply, kept], ?_⟩
    · rv_spots
    · simp only [Slots, sigSaved, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> rv_norm [kept, link]
    · rw [ite_eq_right (by simp [empty])]
      exact ⟨by dsimp only; decide, rfl, rfl, rfl, rfl, status⟩

/-- A strict signature leads to the exit. -/
private theorem sigPass (linked : Linked p m)
    (mask : r 8 = X86.Eval.Consensus.argument flags) (ok : r 10 = 1) :
    CheckedArrives p ⟨sigRule + 146, r, m⟩ (fun t => t.pc = sigRule + 104 ∧ t.mem = m ∧
      ∀ j ∈ [2, 3, 4, 19, 23, 24, 25, 26, 27], t.regs j = r j) := by
  have ex := (linked .sigEncoding).2
  replace linked := (linked .sigEncoding).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨-, m8, m2⟩ := sigMasks flags
  rv_steps 3 linked ex linked [mask, ok, m8, m2, show (1#64 == 0#64) = false from by decide,
    beq_self_eq_true] 104
  exact ⟨_, .refl, rfl, rfl, by simp [put_apply]⟩

/-- Any other signature stores the error. -/
private theorem sigFail (linked : Linked p m) (status : r 18 = err) (failed : r 10 = 0)
    (nonzero : err ≠ 0) (write : DataAccess p.writable err 4) :
    CheckedArrives p ⟨sigRule + 146, r, m⟩ (fun t => t.pc = sigRule + 106 ∧
      t.mem = storeLE 4 m err 23#64 ∧ t.regs 10 = 0 ∧
      ∀ j ∈ [2, 3, 4, 19, 23, 24, 25, 26, 27], t.regs j = r j) := by
  have ex := (linked .sigEncoding).2
  replace linked := (linked .sigEncoding).1
  simp only [Code.base, Code.image] at linked ex
  have some : (err == 0#64) = false := beq_eq_false_iff_ne.mpr nonzero
  rv_steps 4 linked ex linked [failed, status, some, beq_self_eq_true] 106
  exact ⟨_, .refl, rfl, rfl, rfl, by simp [put_apply]⟩

/-- The exit returns one. -/
private theorem sigOne (linked : Linked p m) :
    CheckedArrives p ⟨sigRule + 104, r, m⟩ (fun t => t.pc = sigRule + 106 ∧ t.mem = m ∧
      t.regs 10 = 1 ∧ ∀ j ∈ [2, 3, 4, 19, 23, 24, 25, 26, 27], t.regs j = r j) := by
  have ex := (linked .sigEncoding).2
  replace linked := (linked .sigEncoding).1
  simp only [Code.base, Code.image] at linked ex
  rv_steps 1 linked ex linked [beq_self_eq_true] 106
  exact ⟨_, .refl, rfl, rfl, rfl, by simp [put_apply]⟩

/-- The epilogue leaves the memory and the result alone. -/
private theorem sigLeave (linked : Linked p m) (room : Room p 4096 96 0 sp)
    (live : SigLive p g sp cell guard back ⟨sigRule + 106, r, m⟩) (even : back.toNat % 2 = 0) :
    CheckedArrives p ⟨sigRule + 106, r, m⟩ (fun t => CallSite (sp + 96#64) g back t ∧
      t.mem = m ∧ t.regs 10 = r 10) := by
  have ex := (linked .sigEncoding).2
  replace linked := (linked .sigEncoding).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨seen, saves, top, gp, tp, hold, kept⟩ := live
  dsimp only at *
  have s2 := seen.read
  simp only [Slots, sigSaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at saves
  obtain ⟨s24, s32, s40, s48, s56, s64, s72, s80, s88, -⟩ := saves
  rv_steps 2 linked ex room [top, hold, seen.value, s24, s32, s40, s48, s56, s64, s72, s80, s88]
  exact ⟨_, .refl, ⟨even_link even, rfl, by simp [saved, put_apply, gp, tp, kept]⟩, rfl, rfl⟩

/-- The rule is a DER test of every byte but the last. -/
private theorem sigVerdict (some : sig ≠ []) (der : flags.derSig = true) :
    Script.Interpreter.checkSignatureEncoding flags sig =
      if Der.isValidSignatureEncoding sig then .ok () else .error .sigDer := by
  rw [Spend.keyHash_encoding flags some, der, X86.Eval.Strict.derPrefix some]
  cases Der.isStrict sig.dropLast <;> rfl

/-- The strict test runs in a frame below. -/
private theorem sigNested {t : State} (linked : Linked p t.mem) (room : Room p 4096 96 0 sp)
    (live : SigLive p g sp cell guard back t) (pc : t.pc = strictDer)
    (link : t.regs 1 = sigRule + 146) (start : t.regs 10 = ptr)
    (stop : t.regs 11 = ptr + word sig.length) (small : sig.length ≤ 520)
    (read : Span p.readable ptr sig.length)
    (apart : DisjointRead (sp - BitVec.ofNat 64 4096) 4192 ptr sig.length)
    (data : ShaReply.argument t.mem ptr (word sig.length) = sig) :
    ∃ w, CheckedTrace p t w ∧ w.pc = sigRule + 146 ∧ SigLive p g sp cell guard back w ∧
      w.regs 8 = t.regs 8 ∧ w.regs 18 = t.regs 18 ∧
      Changes (spots sp [(18446744073709551592#64, 24)]) t.mem w.mem ∧
      w.regs 10 = if Der.isValidSignatureEncoding sig then 1 else 0 := by
  have inner : sp + 18446744073709551584#64 + 32#64 = sp := by
    rw [BitVec.add_assoc]
    exact BitVec.add_zero sp
  have low : sp + 18446744073709551584#64 - BitVec.ofNat 64 64 = sp + 18446744073709551520#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have within : Part (sp + 18446744073709551584#64 - BitVec.ofNat 64 64, 96)
      (sp - BitVec.ofNat 64 4096, 4192) := by
    rw [low]
    exact frame_part (depth := 4096) (size := 96) _ _ (by decide)
  have room1 : Room p 64 32 0 (sp + 18446744073709551584#64) := by
    refine ⟨room.even _ 16 (by decide), ?_, ?_⟩ <;> rw [low]
    · exact room.span _ _ (by decide)
    · exact room.own _ _ (by decide)
  obtain ⟨w, path, site, keep, bit⟩ := strictRule (g := t.regs) linked room1
    ⟨pc, rfl, link, live.regs.1.trans inner.symm, fun _ _ => rfl⟩ (by decide)
    (live.seen.step (rs := []) .refl (by simp) within) start stop (by omega) (sigBytes read data)
    ((Apart.of_reads (r := (ptr, sig.length)) apart).mono within).reads
  rw [spots_shift] at keep
  have keep : Changes (spots sp [(18446744073709551592#64, 24)]) t.mem w.mem :=
    keep.parts (spots_parts (by decide))
  refine ⟨w, path, site.pc, ⟨live.seen.step keep (frame_parts (depth := 4096) (size := 96)
    (by decide)) .refl, live.slots.changes keep (lo := 24) (n := 72)
      (StackBlock.clearSpot sp 24 72 (by decide)) (by simp [sigSaved]), ?_⟩,
      site.kept 8 (by simp [saved]), site.kept 18 (by simp [saved]), keep, bit⟩
  have kept := site.kept
  rw [saved_all] at kept
  rw [site.top, inner]
  simp only [kept]
  exact ⟨trivial, live.regs.2⟩

/-- The function decides the encoding rule. -/
theorem signatureRule (ses : Session p H lib S base cell) (frame : StackFrame S 4096 96 sp)
    (work : HeapWork H S base u.mem mine k) (call : Calling (sp + 96#64) g m sigRule back u)
    (even : back.toNat % 2 = 0) (one : u.regs 10 = vec)
    (mask : u.regs 11 = X86.Eval.Consensus.argument flags) (status : u.regs 12 = err)
    (access : Span p.readable vec 16) (align : vec.toNat % 8 = 0)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4096) 4192 vec 16)
    (first : readLE u.mem vec 8 = ptr) (last : readLE u.mem (vec + 8#64) 8 = ptr + word sig.length)
    (small : sig.length ≤ 520) (read : Span p.readable ptr sig.length)
    (apart : DisjointRead (sp - BitVec.ofNat 64 4096) 4192 ptr sig.length)
    (data : ShaReply.argument u.mem ptr (word sig.length) = sig)
    (nonzero : err ≠ 0) (write : DataAccess p.writable err 4)
    (clear : DisjointRead err 4 (sp - BitVec.ofNat 64 4096) 4192)
    (guardClear : DisjointRead err 4 cell 8) (slotClear : DisjointRead err 4 guardSlot 8) :
    ∃ v, CheckedTrace p u v ∧ CallSite (sp + 96#64) g back v ∧
      ∃ heap, Changes (spots sp [(18446744073709551592#64, 24), (24, 72)]) u.mem heap ∧
        (Script.Interpreter.checkSignatureEncoding flags sig = .ok () ∧ v.regs 10 = 1 ∧
            v.mem = heap ∨
          Script.Interpreter.checkSignatureEncoding flags sig = .error .sigDer ∧ v.regs 10 = 0 ∧
            v.mem = storeLE 4 heap err 23#64) := by
  have linked := ses.code work
  have room := frame.room ses
  have seen := frame.seen ses work
  have link := call.link
  have top := call.top
  obtain ⟨pc, r, m0⟩ := u
  obtain ⟨rfl, rfl, -, -, kept⟩ := call
  dsimp only at *
  obtain ⟨t, path, keep, saves, top1, gp, tp, hold, high, state⟩ := sigEnter linked room seen top
    kept link one mask status access align gap first last (by omega)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at high
  have live : SigLive p g sp cell (readLE base cell 8) back t :=
    ⟨seen.step keep (frame_parts (depth := 4096) (size := 96) (by decide)) .refl, saves, top1, gp,
      tp, hold, high⟩
  -- the epilogue
  have leave {t : State} (path : CheckedTrace p ⟨sigRule, r, m0⟩ t) (pc : t.pc = sigRule + 106)
      (live : SigLive p g sp cell (readLE base cell 8) back t) :
      ∃ v, CheckedTrace p ⟨sigRule, r, m0⟩ v ∧ CallSite (sp + 96#64) g back v ∧
        v.mem = t.mem ∧ v.regs 10 = t.regs 10 := by
    have linked2 := linked.trace path
    obtain ⟨pc0, r1, m1⟩ := t
    dsimp only at *
    subst pc
    obtain ⟨v, path2, site, mem, bit⟩ := sigLeave linked2 room live even
    exact ⟨v, path.trans path2, site, mem, bit⟩
  -- the exit that returns one
  have good {t : State} (path : CheckedTrace p ⟨sigRule, r, m0⟩ t) (pc : t.pc = sigRule + 104)
      (live : SigLive p g sp cell (readLE base cell 8) back t) :
      ∃ v, CheckedTrace p ⟨sigRule, r, m0⟩ v ∧ CallSite (sp + 96#64) g back v ∧
        v.mem = t.mem ∧ v.regs 10 = 1 := by
    have linked2 := linked.trace path
    obtain ⟨pc0, r1, m1⟩ := t
    dsimp only at *
    subst pc
    obtain ⟨w, path2, pc, mem, bit, same⟩ := sigOne (r := r1) linked2
    obtain ⟨v, path, site, mem2, bit2⟩ := leave (path.trans path2) pc (live.same mem same)
    exact ⟨v, path, site, mem2.trans mem, bit2.trans bit⟩
  by_cases skip : sig = [] ∨ flags.derSig = false
  · rw [ite_eq_left skip] at state
    obtain ⟨v, path, site, mem, bit⟩ := good path state live
    refine ⟨v, path, site, t.mem, keep.mono (by simp +contextual [spots]), .inl ⟨?_, bit, mem⟩⟩
    rcases skip with rfl | der
    · simp [Script.Interpreter.checkSignatureEncoding]
    · simp [Script.Interpreter.checkSignatureEncoding, der]
  rw [ite_eq_right skip] at state
  obtain ⟨some, der⟩ := not_or.mp skip
  have der : flags.derSig = true := by simpa using der
  obtain ⟨pc1, link1, start, stop, mask1, err1⟩ := state
  obtain ⟨w, path2, pc2, live2, r8, r18, keep2, bit⟩ := sigNested (linked.trace path) room live pc1
    link1 start stop small read apart ((keep.argument (by
      rw [Counts.value (by omega)]
      exact frame_clear (depth := 4096) (size := 96) apart (by decide))).trans data)
  have path1 : CheckedTrace p ⟨sigRule, r, m0⟩ w := path.trans path2
  have keep1 : Changes (spots sp [(18446744073709551592#64, 24), (24, 72)]) m0 w.mem :=
    (keep.mono (by simp +contextual [spots])).trans (keep2.mono (by simp +contextual [spots]))
  have linked2 := linked.trace path1
  obtain ⟨pc0, r2, m2⟩ := w
  dsimp only at *
  subst pc2
  cases hit : Der.isValidSignatureEncoding sig
  · rw [hit] at bit
    obtain ⟨x, path4, pc4, mem4, zero, same⟩ := sigFail linked2 (r18.trans err1) bit nonzero write
    have one4 : Changes [(err, 4)] m2 (storeLE 4 m2 err 23#64) :=
      .store (base := err) (size := 4) (off := 0) (by simp) (by decide) (by simp) _ _
    have outer : Apart (err, 4) (sp - BitVec.ofNat 64 4096, 4192) := .of_reads clear
    have s := live2.seen
    have live3 : SigLive p g sp cell (readLE base cell 8) back
        ⟨sigRule + 146, r2, storeLE 4 m2 err 23#64⟩ :=
      ⟨⟨s.slotRead, (one4.read (.single slotClear)).trans s.slot, s.slotGap, s.read,
        (one4.read (.single guardClear)).trans s.value, s.gap⟩,
        live2.slots.changes one4 (lo := 24) (n := 72) (.single (outer.mono_right
          (frame_part (depth := 4096) (size := 96) 24#64 72 (by decide))).reads)
          (by simp [sigSaved]), live2.regs⟩
    obtain ⟨v, path, site, same2, bit2⟩ := leave (path1.trans path4) pc4 (live3.same mem4 same)
    exact ⟨v, path, site, m2, keep1, .inr ⟨by rw [sigVerdict some der, hit]; rfl,
      bit2.trans zero, same2.trans mem4⟩⟩
  · rw [hit] at bit
    obtain ⟨x, path4, pc4, mem4, same⟩ := sigPass linked2 (r8.trans mask1) bit
    obtain ⟨v, path, site, same2, bit2⟩ := good (path1.trans path4) pc4 (live2.same mem4 same)
    exact ⟨v, path, site, m2, keep1, .inl ⟨by rw [sigVerdict some der, hit]; rfl, bit2,
      same2.trans mem4⟩⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
