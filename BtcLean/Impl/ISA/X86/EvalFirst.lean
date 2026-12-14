import BtcLean.Impl.ISA.X86.EvalReader

/-!
  # First iteration of a nonempty base script on x86-64

  The interpreter has three copies of its input pointers. The reader
  updates only the current cursor. The size test uses the original
  length and the loop compares the current pointer with the saved end.

  Checked claims:
  * The checker, execution data, start and flags survive the prologue.
  * The first iteration starts with empty work vectors, no pending
    conditionals, count zero and the supplied minimal-push bit.
  * Both storage layouts retain the stack argument and saved status slot.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m heap : Memory} {f : Flags}
  {base sp fs err data first last canary ret : Word} {n : Nat}

/-- The initialized state before the first length load in the loop. -/
def First (base sp fs err first last : Word) (r : Nat → Word) (t : State) : Prop :=
  t.pc = base + 490 ∧ t.fsBase = fs ∧ Live sp (r 6) t.regs ∧ References t.mem sp ∧
  (readLE t.mem (sp + 96#64) 4).truncate 32 = 0 ∧
  (readLE t.mem (sp + 112#64) 4).truncate 32 = -1 ∧
  (readLE t.mem (sp + 68#64) 4).truncate 32 = (r 2).truncate 32 &&& 64 ∧
  readLE t.mem (sp + 184#64) 8 = first ∧ readLE t.mem (sp + 144#64) 8 = last ∧
  readLE t.mem (sp + 152#64) 8 = err ∧ readLE t.mem (sp + 160#64) 8 = r 7 ∧
  (readLE t.mem (sp + 168#64) 4).truncate 32 = 0 ∧ readLE t.mem (sp + 66#64) 1 = 1 ∧
  Core.Output.Header t.mem (sp + 288#64) 0 0 0 ∧
  readLE t.mem (sp + 320#64) 8 = 0 ∧ readLE t.mem (sp + 328#64) 8 = 0

private theorem entered (outs : Outputs p sp err data)
    (spill : Framed (pending err data m) heap (sp + 67#64) 5)
    {out : Memory} (writes : Framed heap out (sp + 96#64) 48) (off : Word) (n : Nat)
    (fits : off.toNat + n ≤ 1848)
    (early : ∀ i : Fin n, 5 ≤ (off + BitVec.ofNat 64 i.val - 67#64).toNat)
    (later : ∀ i : Fin n, 48 ≤ (off + BitVec.ofNat 64 i.val - 96#64).toNat) :
    readLE out (sp + off) n = readLE m (sp + off) n := by
  rw [writes _ _ (DisjointRead.atOffsets sp later)]
  exact initialRead outs spill off n fits early

/-- The four CHECKSIG inputs that precede the mutable loop fields.
The flags occupy a separate word between the two counters. -/
def InputSlots (m : Memory) (sp first checker : Word) (r : Nat → Word) : Prop :=
  readLE m (sp + 72#64) 8 = checker ∧ readLE m (sp + 80#64) 8 = r 9 ∧
  readLE m (sp + 88#64) 8 = first ∧ (readLE m (sp + 104#64) 4).truncate 32 = (r 2).truncate 32

private theorem countedStart (mapped : Mapped base body m)
    (safe : DisjointRead sp 1848 base body.size)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (live : Live sp (r 6) regs)
    (args : Prepared heap m sp err (r 9) first last) (more : first.toNat < last.toNat)
    (stack : readLE heap (sp + 160#64) 8 = r 7)
    (ver : (readLE heap (sp + 168#64) 4).truncate 32 = 0)
    (flags : (readLE heap (sp + 104#64) 4).truncate 32 = (r 2).truncate 32)
    (outs : Outputs p sp err (r 9)) (exec : UserSpan p.executable base coreAMD64EvalScript.size)
    (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨if err = 0 then base + 886 else base + 335, regs, f, m, fs⟩ (fun t =>
      First base sp fs err first last r t ∧ (readLE t.mem (sp + 100#64) 4).truncate 32 = 0 ∧
      (readLE t.mem (sp + 108#64) 4).truncate 32 = 0 ∧
      Framed (pending err (r 9) m) t.mem sp 1784 ∧
      InputSlots t.mem sp first (readLE m (sp + 72#64) 8) r) := by
  obtain ⟨fields, start, stop, cursor, empty, alt, endAlt, ptr, version, saved⟩ := args
  obtain ⟨valid, ⟨pc, rs, fl, mem, seg⟩, test, dest, active, thread, spill, minimal⟩ :=
    testLoop (fs := fs) (f := f) mapped access write live fields
      (fun _ => (exec.2 8094 (by decide +kernel)).1) outs ex
  dsimp only at dest active thread spill minimal
  rw [start, stop, ite_eq_left more] at dest
  subst pc seg
  obtain ⟨_, t, run, target, tls, keep, refs, enabled, depth, count, pos, writes, savedFlags⟩ :=
    beginLoop (f := fl) (fs := fs) (preserve test mapped ex) safe write active.2.1 ex true
  have old := entered outs spill writes
  refine ⟨valid, t, test.trans run, ⟨target, tls, ?_, refs, depth, enabled, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, count, pos, ?_, ?_⟩
  · simpa (disch := decide) only [Live, keep] using active
  · rw [writes _ _ (DisjointRead.atOffsets sp (by decide)), minimal, saved, flags]
  · exact (old _ _ (by decide) (by decide) (by decide)).trans cursor
  · exact (old _ _ (by decide) (by decide) (by decide)).trans stop
  · exact (old _ _ (by decide) (by decide) (by decide)).trans fields.1
  · exact (old _ _ (by decide) (by decide) (by decide)).trans (ptr.trans stack)
  · rw [old _ _ (by decide) (by decide) (by decide), version, ver]
  · exact (old _ _ (by decide) (by decide) (by decide)).trans fields.2.2
  · unfold Core.Output.Header at empty ⊢
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at empty ⊢
    exact ⟨(old _ _ (by decide) (by decide) (by decide)).trans empty.1,
      (old _ _ (by decide) (by decide) (by decide)).trans empty.2.1,
      (old _ _ (by decide) (by decide) (by decide)).trans empty.2.2⟩
  · exact (old _ _ (by decide) (by decide) (by decide)).trans alt
  · exact (old _ _ (by decide) (by decide) (by decide)).trans endAlt
  · intro a n gap
    exact (writes _ _ (gap.storeField 96 48 (by decide))).trans
      (spill _ _ (gap.storeField 67 5 (by decide)))
  refine ⟨old _ _ (by decide) (by decide) (by decide),
    (old _ _ (by decide) (by decide) (by decide)).trans fields.2.1,
    (old _ _ (by decide) (by decide) (by decide)).trans start, ?_⟩
  rw [savedFlags, initialRead outs spill _ _ (by decide) (by decide), saved, flags]

/-- With a byte remaining and base version selected, the interpreter
sets the initial execution data and reaches the reader loop with its
saved fields, script pointers and empty work vectors. -/
theorem startLoop (mapped : Mapped base body m)
    (safe : DisjointRead sp 1848 base body.size)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (live : Live sp (r 6) regs)
    (args : Prepared heap m sp err (r 9) first last) (more : first.toNat < last.toNat)
    (stack : readLE heap (sp + 160#64) 8 = r 7)
    (ver : (readLE heap (sp + 168#64) 4).truncate 32 = 0)
    (flags : (readLE heap (sp + 104#64) 4).truncate 32 = (r 2).truncate 32)
    (outs : Outputs p sp err (r 9)) (exec : UserSpan p.executable base coreAMD64EvalScript.size)
    (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨if err = 0 then base + 886 else base + 335, regs, f, m, fs⟩ (fun t =>
      First base sp fs err first last r t ∧ Framed (pending err (r 9) m) t.mem sp 1784) := by
  obtain ⟨initial, t, path, ready, _, _, frame, _⟩ :=
    countedStart (f := f) (fs := fs) mapped safe access write live args more stack ver flags
      outs exec ex
  exact ⟨initial, t, path, ready, frame⟩

private theorem retainedAt {out : Memory}
    (caller : Caller p m sp fs err (r 9) canary ret)
    (outs : Outputs p sp err (r 9)) (saved : Saved heap sp err canary r)
    (frame : Framed m heap sp 1848)
    (loop : Framed (pending err (r 9) heap) out sp 1784) :
    Retained p out sp fs ret r := by
  obtain ⟨tls, safe, outside, value, arg, apart, link, valid⟩ := caller
  have kept := Retained.of_saved (m := heap) (p := p) (ret := ret) (data := r 9) (fs := fs)
    ⟨tls, safe, outside, (frame _ _ safe).trans value, arg, apart,
      (frame _ _ (ret_apart sp)).trans link, valid⟩ saved
  have exactRead (a : Word) (sep : DisjointRead sp 1848 a 8) (ok : Outside err (r 9) a 8) :
      readLE out a 8 = readLE heap a 8 := by
    rw [loop _ _ (fun i hi => le_trans (by decide : 1784 ≤ 1848) (sep i hi)),
      pending_read heap ok]
  apply kept.after _ (exactRead _ safe outside) (exactRead _ (ret_apart sp) apart)
  intro off lo hi
  rw [loop]
  · apply pending_read
    obtain ⟨pos, init, status⟩ := outs
    refine ⟨?_, ?_, fun h => ?_⟩
    · simpa using pos.2.field off.toNat 8 hi
    · simpa using init.2.field off.toNat 8 hi
    · simpa using (status h).2.field off.toNat 8 hi
  · intro i h
    rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- The initialized loop reaches its first length load with a zero
operation count and opcode position, saved registers, and the caller's live fields intact.
The extended result includes the checker slots. -/
theorem firstIterationCounters (ready : Warm p m base sp)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (aligned : sp.toNat % 16 = 0) (stack : r 4 = sp + 1848)
    (baseVer : (r 8).truncate 32 = 0)
    (arg : UserSpan p.readable (sp + 1856#64) 8)
    (slot : readLE m (sp + 1856#64) 8 = err)
    (caller : Caller p m sp fs err (r 9) canary ret) (out : Outputs p sp err (r 9))
    (size : UserSpan p.readable (r 6 + 28) 4) (ptr : UserSpan p.readable (r 6) 8)
    (storage : Core.Storage m (r 6) first n) (apart : DisjointRead sp 1848 (r 6) 32)
    (bound : n ≤ 10000) (endPtr : first + word n = last) (more : first.toNat < last.toNat)
    (carry : Bool := false) :
    CheckedArrives p ⟨base, r, f, m, fs⟩ (fun t =>
      First base sp fs err first last r t ∧ (readLE t.mem (sp + 100#64) 4).truncate 32 = 0 ∧
      (readLE t.mem (sp + 108#64) 4).truncate 32 = 0 ∧
      Retained p t.mem sp fs ret r ∧
      WithInputs carry (Framed (pending err (r 9) m) t.mem sp 1848)
        (InputSlots t.mem sp first (r 1) r)) := by
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have image := region_mapped ready.text 0 2048
  have fetch := region_span ready.exec fits
  have safe := region_apart ready.safe fits
  rw [BitVec.add_zero, ← body_eq] at image fetch safe
  have ⟨tls, key, _, value, _⟩ := caller
  obtain ⟨valid, ⟨pc, regs, flags, heap, seg⟩, init, dest, top, bp, script, fsEq, frame, saved⟩ :=
    initialized (f := f) ready write stack arg slot tls key value
  dsimp only at dest top bp script fsEq frame saved
  subst pc seg
  have live : Live sp (r 6) regs := ⟨top, bp, script⟩
  have ⟨_, _, _, _, _, _, _, stk, bits, checker, ver, execData, errSlot⟩ := saved
  obtain ⟨_, ⟨pc, rs, fl, mem, seg⟩, test, dest, keep, thread,
    changes, zero, args, vec, old, unchanged⟩ :=
    versionSlots (fs := fs) (f := flags) (preserve init image fetch) access write live
      errSlot execData (ver.trans baseVer) fetch true
  dsimp only at dest keep thread changes zero args vec old
  subst pc seg
  have before := init.trans test
  have object := storage.after frame apart
  have next : Framed heap mem sp 1848 :=
    fun a j gap => changes a j (fun i h => le_trans (by decide : 1784 ≤ 1848) (gap i h))
  obtain ⟨_, ⟨pc, rs', fl', mem', seg⟩, setup, dest, active, thread, writes, fields, prior⟩ :=
    position (fs := fs) (f := fl) (preserve before image fetch) safe access write aligned keep
      args (object.after next apart) bound size ptr zero fetch
  dsimp only at dest active thread writes fields prior
  rw [endPtr] at fields
  subst pc seg
  have prefixRun := before.trans setup
  obtain ⟨_, t, steps, result, count, pos, fresh, inputs⟩ :=
    countedStart (fs := fs) (f := fl') (r := r) (preserve prefixRun image fetch) safe access write
      active fields more (vec.trans stk) zero ((congrArg (BitVec.truncate 32) old).trans bits)
      out ready.exec fetch
  rw [prior, unchanged, checker] at inputs
  have loop : Framed (pending err (r 9) heap) t.mem sp 1784 := fun a j gap =>
    (fresh _ _ gap).trans (pending_frame err (r 9) (fun a j h =>
      (writes _ _ h).trans (changes _ _ h)) a j gap)
  refine ⟨valid, t, prefixRun.trans steps, result, count, pos,
    retainedAt caller out saved frame loop, WithInputs.intro ?_ inputs⟩
  intro a j gap
  exact (loop a j (fun i hi => le_trans (by decide : 1784 ≤ 1848) (gap i hi))).trans
    (pending_frame err (r 9) frame _ _ gap)

/-- The initialized loop reaches its first length load with a zero
operation count, saved registers, and the caller's live fields intact. -/
theorem firstIterationCount (ready : Warm p m base sp)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (aligned : sp.toNat % 16 = 0) (stack : r 4 = sp + 1848)
    (baseVer : (r 8).truncate 32 = 0)
    (arg : UserSpan p.readable (sp + 1856#64) 8)
    (slot : readLE m (sp + 1856#64) 8 = err)
    (caller : Caller p m sp fs err (r 9) canary ret) (out : Outputs p sp err (r 9))
    (size : UserSpan p.readable (r 6 + 28) 4) (ptr : UserSpan p.readable (r 6) 8)
    (storage : Core.Storage m (r 6) first n) (apart : DisjointRead sp 1848 (r 6) 32)
    (bound : n ≤ 10000) (endPtr : first + word n = last) (more : first.toNat < last.toNat)
    (carry : Bool := false) :
    CheckedArrives p ⟨base, r, f, m, fs⟩ (fun t =>
      First base sp fs err first last r t ∧ (readLE t.mem (sp + 100#64) 4).truncate 32 = 0 ∧
      Retained p t.mem sp fs ret r ∧
      WithInputs carry (Framed (pending err (r 9) m) t.mem sp 1848)
        (InputSlots t.mem sp first (r 1) r)) := by
  obtain ⟨valid, t, path, state, count, _, kept, frame⟩ :=
    firstIterationCounters (f := f) ready access write aligned stack baseVer arg slot caller out
      size ptr storage apart bound endPtr more carry
  exact ⟨valid, t, path, state, count, kept, frame⟩

/-- A nonempty base script through 10,000 bytes reaches the first
length load from the linked entry. The caller's register saves and
link are intact. The only writes outside the frame initialize execution
data and the optional error slot. -/
theorem firstIteration (ready : Warm p m base sp)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (aligned : sp.toNat % 16 = 0) (stack : r 4 = sp + 1848)
    (baseVer : (r 8).truncate 32 = 0)
    (arg : UserSpan p.readable (sp + 1856#64) 8)
    (slot : readLE m (sp + 1856#64) 8 = err)
    (caller : Caller p m sp fs err (r 9) canary ret) (out : Outputs p sp err (r 9))
    (size : UserSpan p.readable (r 6 + 28) 4) (ptr : UserSpan p.readable (r 6) 8)
    (storage : Core.Storage m (r 6) first n) (apart : DisjointRead sp 1848 (r 6) 32)
    (bound : n ≤ 10000) (endPtr : first + word n = last) (more : first.toNat < last.toNat) :
    CheckedArrives p ⟨base, r, f, m, fs⟩ (fun t =>
      First base sp fs err first last r t ∧ Retained p t.mem sp fs ret r ∧
      Framed (pending err (r 9) m) t.mem sp 1848) := by
  obtain ⟨initial, t, path, ready, _, saved, frame⟩ :=
    firstIterationCount (f := f) ready access write aligned stack baseVer arg slot caller out
      size ptr storage apart bound endPtr more
  exact ⟨initial, t, path, ready, saved, frame⟩

end BtcLean.Impl.ISA.X86.Eval
