import BtcLean.Impl.ISA.X86.CallSite
import BtcLean.Impl.ISA.X86.Calling
import BtcLean.Impl.ISA.X86.CheckSigLinked
import BtcLean.Impl.ISA.X86.CountTests
import BtcLean.Impl.ISA.Slices
import BtcLean.Impl.ISA.Spend.KeyHashEncodingError
import BtcLean.Impl.ISA.X86.EvalConsensusAfter
import BtcLean.Impl.ISA.X86.EvalConsensusMask
import BtcLean.Impl.ISA.X86.EvalStrictPredicate
import BtcLean.Impl.ISA.X86.HeapCall
import BtcLean.Impl.ISA.X86.Slots

/-!
  # The signature encoding rule for any operand on x86-64

  CheckSignatureEncoding accepts an empty signature. With DERSIG it asks
  IsValidSignatureEncoding about any other. Consensus never sets the
  policy flags that would add more tests.

  Checked claims:
  * The function returns one exactly if the encoding rule passes.
  * Otherwise it returns zero and stores SIG_DER.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Secp256k1
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {u : State} {sp fs vec ptr err back guard : Word} {flags : Script.Flags} {sig : List UInt8}

/-- The linked address of CheckSignatureEncoding. -/
abbrev sigRule : Word := coreAMD64CheckSignatureEncodingBase

/-- The words that the epilogue reads. -/
private def sigSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(24, guard), (40, g 3), (48, g 5), (56, g 12), (64, g 13), (72, g 14), (80, g 15), (88, back)]

/-- The memory after the prologue. -/
private def sigMem (m : Memory) (sp guard : Word) (r : Nat → Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 80#64) (r 15))
    (sp + 72#64) (r 14)) (sp + 64#64) (r 13)) (sp + 56#64) (r 12)) (sp + 48#64) (r 5))
      (sp + 40#64) (r 3)) (sp + 24#64) guard

private theorem sigStored (kept : ∀ j ∈ calleeSaved, r j = g j)
    (link : readLE m (sp + 88#64) 8 = back) :
    Changes (spots sp [(24, 8), (40, 48)]) m (sigMem m sp guard r) ∧
      Slots (sigMem m sp guard r) sp (sigSaved g guard back) := by
  rw [calleeSaved_all] at kept
  unfold sigMem
  constructor
  · spot_changes
  · simp only [Slots, sigSaved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [kept, link]

/-- The prologue leads to the exit or to the strict test. -/
private theorem sigEnter (linked : Linked p m) (room : StackRoom p 4112 96 0 sp)
    (top : r 4 = sp + 88#64) (kept : ∀ j ∈ calleeSaved, r j = g j)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 4112) 4208 (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 88#64) 8 = back)
    (one : r 7 = vec) (mask : r 6 = Eval.Consensus.argument flags) (status : r 2 = err)
    (access : UserSpan p.readable vec 16)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4112) 4208 vec 16)
    (first : readLE m vec 8 = ptr) (last : readLE m (vec + 8#64) 8 = ptr + word sig.length)
    (small : sig.length < 2 ^ 31) :
    CheckedArrives p ⟨sigRule + 0, r, f, m, fs⟩ (fun t => ∃ q heap,
      Changes (spots sp [(24, 8), (40, 48)]) m heap ∧ Slots heap sp (sigSaved g guard back) ∧
      if sig = [] ∨ flags.derSig = false then t.pc = sigRule + 106 ∧ t.fsBase = fs ∧
        t.regs 4 = sp ∧ t.mem = heap
      else Calling sp fs q heap coreAMD64IsValidSignatureEncodingBase (sigRule + 163) t ∧
        t.regs 7 = ptr ∧ t.regs 6 = ptr + word sig.length ∧
        q 5 = Eval.Consensus.argument flags ∧ q 12 = err) := by
  have ex := (linked .sigEncoding).2
  replace linked := (linked .sigEncoding).1
  simp only [Code.base, Code.image] at linked ex
  rw [calleeSaved_all] at kept
  have a8 : UserSpan p.readable (vec + 8#64) 8 := access.field 8 8 (by decide)
  have a0 : UserSpan p.readable vec 8 := by simpa using access.field 0 8 (by decide)
  have g8 := gap.field 8 8 (by decide)
  have g0 : DisjointRead (sp - BitVec.ofNat 64 4112) 4208 vec 8 := fun i lt => gap i (by omega)
  obtain ⟨-, -, -, -, m8, m14⟩ := Eval.Consensus.masks flags
  have m8 : (Eval.Consensus.argument flags).truncate 8 &&& 8#8 = 0#8 := m8
  have m14 : (Eval.Consensus.argument flags).truncate 8 &&& 14#8 =
    if flags.derSig then 4#8 else 0#8 := m14
  have m2 : Eval.Consensus.argument flags &&& 2#64 = 0#64 := Eval.Consensus.hashType flags
  have move := Eval.Consensus.move flags
  x86_steps 8 linked ex room [top, one, first, last, StackReads.foreign away,
    StackReads.foreignTop away, StackReads.foreign g8, StackReads.foreignTop g8,
    StackReads.foreign g0, StackReads.foreignTop g0, canary, mask] 106 152
  have done := sigStored (r := r) (g := g) (guard := guard) (by simpa only [calleeSaved_all]) link
  by_cases empty : sig = []
  · subst empty
    simp only [List.length_nil, word, BitVec.add_zero, beq_self_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, r, _, done.1, done.2, ?_⟩
    rw [ite_eq_left (.inl trivial)]
    exact ⟨rfl, rfl, by simp [put_apply], rfl⟩
  have some : 0 < sig.length := List.length_pos_iff.mpr empty
  rw [BEq.comm (a := ptr), Counts.differ ptr some (by omega)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases der : flags.derSig
  · rw [der] at m14
    x86_steps 3 linked ex room [mask, m14, m8, m2, move, status, Bool.false_eq_true,
      ↓reduceIte, BitVec.reduceSignExtend, BitVec.truncate_eq_setWidth,
      BitVec.zeroExtend_eq_setWidth, BitVec.reduceSetWidth, beq_self_eq_true, Bool.not_true] 106
    refine ⟨by dsimp only; decide, _, .refl, r, _, done.1, done.2, ?_⟩
    rw [ite_eq_left (.inr trivial)]
    exact ⟨rfl, rfl, by simp [put_apply], rfl⟩
  · rw [der] at m14
    x86_steps 2 linked ex room [mask, m14, move, status, Bool.false_eq_true,
      ↓reduceIte, BitVec.reduceSignExtend, BitVec.truncate_eq_setWidth,
      BitVec.zeroExtend_eq_setWidth, BitVec.reduceSetWidth, BitVec.reduceBEq, Bool.not_false] 106
    refine ⟨by dsimp only; decide, _, .refl, fun j => if j = 3 then vec else
      if j = 5 then Eval.Consensus.argument flags else if j = 12 then err else
      if j = 13 then ptr + word sig.length else if j = 14 then ptr else r j, _, done.1, done.2, ?_⟩
    rw [ite_eq_right (by simp [empty])]
    refine ⟨⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, ?_⟩,
      ?_, ?_, rfl, rfl⟩ <;> simp [calleeSaved, put_apply, one]

/-- A strict signature leads to the exit. -/
private theorem sigPass (linked : Linked p m) (top : r 4 = sp)
    (mask : r 5 = Eval.Consensus.argument flags) (ok : r 0 = 1) :
    CheckedArrives p ⟨sigRule + 163, r, f, m, fs⟩ (fun t => t.pc = sigRule + 106 ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ t.mem = m) := by
  have ex := (linked .sigEncoding).2
  replace linked := (linked .sigEncoding).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨-, u, path, pc, tls, mem, rsp⟩ := Eval.Consensus.strictPass (f := f) (fs := fs)
    (sp := sp - 96) linked ex (by rw [BitVec.sub_add_cancel]; exact top) mask ok
  exact ⟨by dsimp only; decide, u, path, pc, tls, by rw [rsp, BitVec.sub_add_cancel], mem⟩

/-- Any other signature stores the error. -/
private theorem sigFail (linked : Linked p m) (top : r 4 = sp) (status : r 12 = err)
    (failed : r 0 = 0) (nonzero : err ≠ 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨sigRule + 163, r, f, m, fs⟩ (fun t => t.pc = sigRule + 111 ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ t.regs 0 = 0 ∧ t.mem = storeLE 4 m err 23) := by
  have ex := (linked .sigEncoding).2
  replace linked := (linked .sigEncoding).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨-, u, path, pc, tls, mem, rsp, zero⟩ := Eval.Consensus.strictFail (f := f) (fs := fs)
    (sp := sp - 96) linked ex (by rw [BitVec.sub_add_cancel]; exact top) status failed nonzero write
  exact ⟨by dsimp only; decide, u, path, pc, tls, by rw [rsp, BitVec.sub_add_cancel], zero, mem⟩

/-- The exit returns one. -/
private theorem sigOne (linked : Linked p m) :
    CheckedArrives p ⟨sigRule + 106, r, f, m, fs⟩ (fun t => t.pc = sigRule + 111 ∧
      t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 0 = 1 ∧ t.mem = m) := by
  have ex := (linked .sigEncoding).2
  replace linked := (linked .sigEncoding).1
  simp only [Code.base, Code.image] at linked ex
  x86_block linked 111
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl⟩

/-- The epilogue leaves the memory and RAX alone. -/
private theorem sigLeave (linked : Linked p m) (room : StackRoom p 4112 96 0 sp) (top : r 4 = sp)
    (tls : UserSpan p.readable (fs + 40#64) 8) (canary : readLE m (fs + 40#64) 8 = guard)
    (saved : Slots m sp (sigSaved g guard back)) (user : back.toNat < 2 ^ 47) :
    CheckedArrives p ⟨sigRule + 111, r, f, m, fs⟩ (fun t => t.pc = back ∧
      t.regs 4 = sp + 96#64 ∧ (∀ j ∈ calleeSaved, t.regs j = g j) ∧ t.fsBase = fs ∧
      t.mem = m ∧ t.regs 0 = r 0) := by
  have ex := (linked .sigEncoding).2
  replace linked := (linked .sigEncoding).1
  simp only [Code.base, Code.image] at linked ex
  simp only [Slots, sigSaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at saved
  obtain ⟨s8, s24, s32, s40, s48, s56, s64, s72, -⟩ := saved
  x86_steps 1 linked ex room [top, s8, canary, BitVec.sub_self, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  simp only [top, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, s24, s32, s40, s48, s56, s64, s72,
    calleeSaved_all]
  refine ⟨by stack_access room, by stack_access room, by stack_access room, by stack_access room,
    by stack_access room, by stack_access room, by stack_access room, user, trivial, trivial, ?_⟩
  simp

/-- Slots of the frame miss a range that the whole frame misses. -/
private theorem missed {a : Word} {n : Nat} {os : List (Word × Nat)}
    (away : DisjointRead (sp - BitVec.ofNat 64 4112) 4208 a n)
    (fit : StackBlock.Within (18446744073709547504#64, 4208) os) : Clear (spots sp os) a n := by
  refine StackBlock.Away.clear (z := (18446744073709547504#64, 4208)) ?_ fit
  rwa [StackBlock.Away, show sp + 18446744073709547504#64 = sp - BitVec.ofNat 64 4112 by
    rw [BitVec.sub_eq_add_neg]; rfl]

/-- The rule is a DER test of every byte but the last. -/
private theorem sigVerdict (some : sig ≠ []) (der : flags.derSig = true) :
    Script.Interpreter.checkSignatureEncoding flags sig =
      if Der.isValidSignatureEncoding sig then .ok () else .error .sigDer := by
  rw [Spend.keyHash_encoding flags some, der, Eval.Strict.derPrefix some]
  cases Der.isStrict sig.dropLast <;> rfl

/-- The function decides the encoding rule. -/
theorem signatureRule (linked : Linked p u.mem) (room : StackRoom p 4112 96 0 sp)
    (call : Calling (sp + 96#64) fs g m sigRule back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 4112) 4208 (fs + 40#64) 8)
    (one : u.regs 7 = vec) (mask : u.regs 6 = Eval.Consensus.argument flags)
    (status : u.regs 2 = err) (access : UserSpan p.readable vec 16)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4112) 4208 vec 16)
    (first : readLE u.mem vec 8 = ptr) (last : readLE u.mem (vec + 8#64) 8 = ptr + word sig.length)
    (small : sig.length ≤ 520) (read : UserSpan p.readable ptr sig.length)
    (apart : DisjointRead (sp - BitVec.ofNat 64 4112) 4208 ptr sig.length)
    (data : ShaReply.argument u.mem ptr (word sig.length) = sig)
    (nonzero : err ≠ 0) (write : UserSpan p.writable err 4)
    (clear : DisjointRead err 4 (sp - BitVec.ofNat 64 4112) 4208)
    (guardClear : DisjointRead err 4 (fs + 40#64) 8) :
    ∃ v, CheckedTrace p u v ∧ CallSite (sp + 96#64) fs g back v ∧
      ∃ heap, Changes (spots sp [(18446744073709551592#64, 8), (18446744073709551608#64, 8),
        (24, 8), (40, 48)]) u.mem heap ∧
        (Script.Interpreter.checkSignatureEncoding flags sig = .ok () ∧ v.regs 0 = 1 ∧
            v.mem = heap ∨
          Script.Interpreter.checkSignatureEncoding flags sig = .error .sigDer ∧ v.regs 0 = 0 ∧
            v.mem = storeLE 4 heap err 23) := by
  have link := call.link
  have top := call.top
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, rfl, -, -, kept⟩ := call
  dsimp only at *
  rw [show sp + 96#64 - 8 = sp + 88#64 by
    rw [linkSlot_eq, BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)] at top
  rw [top] at link
  obtain ⟨-, t, path, q, heap, keep, saved, state⟩ := sigEnter (f := f) (guard := _) linked room top
    kept tls away rfl link one mask status access gap first last (by omega)
  have linked1 := linked.trace path
  -- the epilogue
  have leave {t : State} (path : CheckedTrace p ⟨sigRule, r, f, m0, fs0⟩ t)
      (pc : t.pc = sigRule + 111) (seg : t.fsBase = fs0) (top : t.regs 4 = sp)
      (canary : readLE t.mem (fs0 + 40#64) 8 = readLE m0 (fs0 + 40#64) 8)
      (saved : Slots t.mem sp (sigSaved g (readLE m0 (fs0 + 40#64) 8) back)) :
      ∃ v, CheckedTrace p ⟨sigRule, r, f, m0, fs0⟩ v ∧ CallSite (sp + 96#64) fs0 g back v ∧
        v.mem = t.mem ∧ v.regs 0 = t.regs 0 := by
    have linked2 := linked.trace path
    obtain ⟨pc0, r1, f1, m1, fs1⟩ := t
    dsimp only at *
    subst pc seg
    obtain ⟨-, v, path2, pc, rsp, kept, tls, mem, bit⟩ := sigLeave (f := f1) linked2 room top tls
      canary saved user
    have path : CheckedTrace p _ v := path.trans path2
    exact ⟨v, path, ⟨pc, rsp, kept, tls, path.direction.trans df⟩, mem, bit⟩
  have canary1 : readLE heap (fs0 + 40#64) 8 = readLE m0 (fs0 + 40#64) 8 :=
    keep.read (missed away (by decide))
  -- the exit that returns one
  have good {t : State} {out : Memory} (path : CheckedTrace p ⟨sigRule, r, f, m0, fs0⟩ t)
      (pc : t.pc = sigRule + 106) (seg : t.fsBase = fs0) (top : t.regs 4 = sp) (mem : t.mem = out)
      (canary : readLE out (fs0 + 40#64) 8 = readLE m0 (fs0 + 40#64) 8)
      (saved : Slots out sp (sigSaved g (readLE m0 (fs0 + 40#64) 8) back)) :
      ∃ v, CheckedTrace p ⟨sigRule, r, f, m0, fs0⟩ v ∧ CallSite (sp + 96#64) fs0 g back v ∧
        v.mem = out ∧ v.regs 0 = 1 := by
    have linked2 := linked.trace path
    obtain ⟨pc0, r1, f1, m1, fs1⟩ := t
    dsimp only at *
    subst pc seg mem
    obtain ⟨-, w, path2, pc, tls, rsp, bit, mem⟩ := sigOne (r := r1) (f := f1) (fs := fs1) linked2
    obtain ⟨v, path, site, same, bit2⟩ := leave (path.trans path2) pc tls (rsp.trans top)
      (mem ▸ canary) (mem ▸ saved)
    exact ⟨v, path, site, same.trans mem, bit2.trans bit⟩
  by_cases skip : sig = [] ∨ flags.derSig = false
  · rw [ite_eq_left skip] at state
    obtain ⟨pc1, tls1, top1, mem1⟩ := state
    obtain ⟨v, path, site, mem, bit⟩ := good path pc1 tls1 top1 mem1 canary1 saved
    refine ⟨v, path, site, heap, keep.mono (by simp +contextual [spots]), .inl ⟨?_, bit, mem⟩⟩
    rcases skip with rfl | der
    · simp [Script.Interpreter.checkSignatureEncoding]
    · simp [Script.Interpreter.checkSignatureEncoding, der]
  rw [ite_eq_right skip] at state
  obtain ⟨some, der⟩ := not_or.mp skip
  have der : flags.derSig = true := by simpa using der
  obtain ⟨call1, start, stop, mask1, err1⟩ := state
  have link1 := call1.link
  have pc1 := call1.pc
  have tls1 := call1.tls
  have top1 := call1.top
  have r5 := (call1.kept 5 (by simp [calleeSaved])).trans mask1
  have r12 := (call1.kept 12 (by simp [calleeSaved])).trans err1
  have keep1 : Changes (spots sp [(18446744073709551608#64, 8), (24, 8), (40, 48)]) m0 t.mem := by
    rw [call1.mem, linkSlot_eq]
    exact StackReads.spot (keep.mono (by simp +contextual [spots])) _ (by decide)
  have d8 : sp + 18446744073709551584#64 + 8 = sp + 18446744073709551592#64 := by
    rw [BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)
  have d24 : sp + 18446744073709551584#64 + 24 = sp - 8 := by
    rw [linkSlot_eq, BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)
  have d32 : sp + 18446744073709551584#64 + 32 = sp := by
    rw [BitVec.add_assoc, show (18446744073709551584#64 + 32 : Word) = 0#64 by decide,
      BitVec.add_zero]
  have count := Counts.value (n := sig.length) (by omega)
  have data1 : ShaReply.argument t.mem ptr (word sig.length) = sig :=
    (keep1.argument (by rw [count]; exact missed apart (by decide))).trans data
  have slot {a : Word} {n : Nat} (gap : DisjointRead (sp - BitVec.ofNat 64 4112) 4208 a n) :
      DisjointRead (sp + 18446744073709551592#64) 8 a n :=
    missed (os := [(18446744073709551592#64, 8)]) gap (by decide)
      (sp + 18446744073709551592#64, 8) (by simp [spots])
  rw [top1] at link1
  have run := Eval.Strict.predicate (sp := sp + 18446744073709551584#64) (s := t)
    (linked1 .strictDer).1 (linked1 .strictDer).2 ⟨read, fun i lt => slice_byte data1 lt⟩ small pc1
    (top1.trans d24.symm) start stop (room.load 18446744073709551584#64 32 (by decide))
    (by rw [tls1]; exact tls) (by rw [d8]; exact room.store _ 8 (by decide))
    (by rw [d8]; exact slot apart) (by rw [d8, tls1]; exact slot away) (by rw [d24, link1]; decide)
  rw [d8, d24, d32] at run
  obtain ⟨before, w, path2, -, last, pc2, mem2, tls2, top2, bp2, status2, bit2⟩ := run
  have path2 : CheckedTrace p t w := path2.tail last
  have path3 : CheckedTrace p ⟨sigRule, r, f, m0, fs0⟩ w := path.trans path2
  have linked3 := linked.trace path3
  have keep2 : Changes (spots sp [(18446744073709551592#64, 8), (18446744073709551608#64, 8),
      (24, 8), (40, 48)]) m0 w.mem := by
    rw [mem2]
    exact StackReads.spot (keep1.mono (by simp +contextual [spots])) _ (by decide)
  have saved2 : Slots w.mem sp (sigSaved g (readLE m0 (fs0 + 40#64) 8) back) := by
    have keep3 : Changes (spots sp [(18446744073709551592#64, 8), (18446744073709551608#64, 8)])
        heap w.mem := by
      rw [mem2, call1.mem, linkSlot_eq]
      spot_changes
    exact saved.changes keep3 (lo := 24) (n := 72) (StackBlock.clearSpot sp 24 72 (by decide))
      (by simp [sigSaved])
  have canary2 : readLE w.mem (fs0 + 40#64) 8 = readLE m0 (fs0 + 40#64) 8 :=
    keep2.read (missed away (by decide))
  have pc3 := pc2.trans link1
  have tls3 := tls2.trans tls1
  have mask2 := bp2.trans r5
  have stat2 := status2.trans r12
  obtain ⟨pc4, r4, f4, m4, fs4⟩ := w
  dsimp only at *
  subst pc3 tls3
  cases hit : Der.isValidSignatureEncoding sig
  · rw [hit] at bit2
    obtain ⟨-, x, path4, pc, tls4, rsp, zero, mem⟩ := sigFail (f := f4) (fs := fs4) linked3 top2
      stat2 bit2 nonzero write
    have clear4 : Clear [(err, 4)] sp 96 := .single fun i lt => by
      simpa using clear.field 4112 96 (by decide) i lt
    have one4 : Changes [(err, 4)] m4 x.mem := by
      rw [mem]
      exact .store (base := err) (size := 4) (off := 0) (by simp) (by decide) (by simp) _ _
    obtain ⟨v, path, site, same, bit⟩ := leave (path3.trans path4) pc tls4 rsp
      ((one4.read (.single guardClear)).trans canary2)
      (saved2.changes one4 (lo := 0) (n := 96) (by simpa using clear4) (by simp [sigSaved]))
    exact ⟨v, path, site, m4, keep2, .inr ⟨by rw [sigVerdict some der, hit]; rfl,
      bit.trans zero, same.trans mem⟩⟩
  · rw [hit] at bit2
    obtain ⟨-, x, path4, pc, tls4, rsp, mem⟩ := sigPass (f := f4) (fs := fs4) linked3 top2 mask2
      bit2
    obtain ⟨v, path, site, same, bit⟩ := good (path3.trans path4) pc tls4 rsp mem canary2 saved2
    exact ⟨v, path, site, m4, keep2, .inl ⟨by rw [sigVerdict some der, hit]; rfl, bit, same⟩⟩

end BtcLean.Impl.ISA.X86.CheckSig
