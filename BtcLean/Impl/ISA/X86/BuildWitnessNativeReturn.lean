import BtcLean.Impl.ISA.X86.BuildWitnessNative

/-!
  # The x86-64 witness helper accepts a native witness program

  This module joins the calls of the witness helper for a locking script that
  is a witness program, with an empty unlocking script.

  Checked claims:
  * The helper returns both error words nil through its caller's link.
  * Its only writes outside its stack space store the version and the program
    in the engine. The presence of a witness does not matter.
-/

namespace BtcLean.Impl.ISA.X86.BuildWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead Apart)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.BuildWitness (stored)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {sp vm data cap ra : Word} {bytes program : List UInt8} {ver : Nat}
  {s : State}

/-- A store in the low part of the frame leaves the saved words alone. -/
private theorem spared {m : Memory} {v off at_ : Word} (low : at_.toNat ≤ 8)
    (fits : 88 ≤ off.toNat ∧ off.toNat + 8 ≤ 161) :
    readLE (storeLE 8 m (sp + at_) v) (sp + off) 8 = readLE m (sp + off) 8 := by
  apply DisjointRead.read_store
  apply DisjointRead.atOffsets
  intro i
  have := i.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- On a native witness program with an empty unlocking script, the helper stores
the version and the program in the engine and returns a nil error. -/
theorem returns_native (pc : s.pc = btcdAMD64BuildWitnessProgramBase) (stack : s.regs 4 = sp)
    (dest : readLE s.mem sp 8 = ra) (canonical : ra.toNat < 2 ^ 47)
    (engine : s.regs 0 = vm) (empty : s.regs 1 = 0) (ptr : s.regs 6 = data)
    (len : s.regs 8 = word bytes.length) (most : s.regs 9 = cap) (nonnull : data ≠ 0)
    (found : Script.witnessProgram? bytes = some (ver, program))
    (build : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram s.mem)
    (method : UserSpan p.executable btcdAMD64BuildWitnessProgramBase
      btcdAMD64BuildWitnessProgram.size)
    (check : Mapped btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram s.mem)
    (test : UserSpan p.executable btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram.size)
    (take : Mapped btcdAMD64ExtractWitnessProgramInfoBase btcdAMD64ExtractWitnessProgramInfo s.mem)
    (split : UserSpan p.executable btcdAMD64ExtractWitnessProgramInfoBase
      btcdAMD64ExtractWitnessProgramInfo.size)
    (read : UserSpan p.readable (frame sp) 161) (write : UserSpan p.writable (frame sp) 161)
    (guard : UserSpan p.readable (s.regs 14 + 16) 8)
    (room : (readLE s.mem (s.regs 14 + 16) 8).toNat < sp.toNat)
    (script : UserSpan p.readable data bytes.length)
    (outside : DisjointRead (frame sp) 161 data bytes.length)
    (contents : ∀ i (hi : i < bytes.length), s.mem (data + word i) = bytes[i].toBitVec)
    (object : UserSpan p.writable vm 440) (apart : DisjointRead vm 440 (frame sp) 161)
    (safe : DisjointRead vm 440 btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (flag : UserSpan p.readable btcdAMD64Barrier 4) (off : readLE s.mem btcdAMD64Barrier 4 = 0)
    (away : DisjointRead vm 440 btcdAMD64Barrier 4)
    (alone : DisjointRead (frame sp) 161 btcdAMD64Barrier 4) :
    Returns p s (fun t =>
      t.pc = ra ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = s.regs 5 ∧ t.regs 14 = s.regs 14 ∧
      t.fsBase = s.fsBase ∧ t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47 ∧
      t.regs 0 = 0 ∧ t.regs 3 = 0 ∧
      ∃ mid, Framed s.mem mid (frame sp) 161 ∧
        t.mem = stored mid vm (word ver) (data + 2) (word program.length) (cap + -2)) := by
  obtain ⟨_, ⟨_, args, fl, heap, _⟩, first, ⟨rfl, top, base, tg, rfl, lo, hi, addr, length, _,
      keep, back, saved, link₀, recv, _⟩, _, none, _, slot, count, bound⟩ :=
    callCheckSlots (fs := s.fsBase) (f := s.flags) (b := (s.regs 10).truncate 8) build method write
      (stack.trans (link sp).symm) guard (by rw [link]; exact room) rfl
  dsimp only at top base tg lo hi addr length keep back saved link₀ recv none slot count bound
  have clear := textAway write test
  have gap := textAway write split
  have own := textAway write method
  have spill := outside.storeField 8 8 (by decide)
  have slot₀ : UserSpan p.readable (frame sp) 8 := by simpa using read.field 0 8 (by decide)
  obtain ⟨_, ⟨_, args, fl, mem, _⟩, body, _, step, addr', top', base', tg', rfl, lo', hi', yes,
      rfl⟩ :=
    Program.isProgram (f := fl) (fs := s.fsBase) (keep.mapped clear check) test
      (clear.storeField 8 8 (by decide)) (write.field 8 8 (by decide)) top slot₀
      (by rw [back]; decide) (addr.trans ptr) (length.trans len) script spill
      (fun i hi => (keep.byte outside hi).trans (contents i hi)) found
  dsimp only at addr' top' base' tg' lo' hi' yes
  rw [back] at addr'
  subst addr'
  have now : Framed s.mem (storeLE 8 heap (frame sp + 8) data) (frame sp) 161 :=
    Framed.write (by decide) keep
  have kept {off : Word} (fits : 88 ≤ off.toNat ∧ off.toNat + 8 ≤ 161) :=
    spared (m := heap) (sp := frame sp) (v := data) (at_ := 8) (by decide) fits
  obtain ⟨_, ⟨_, args', fl', mem', _⟩, path, rfl, top₂, base₂, tg₂, rfl, lo₂, hi₂, addr₂, length₂,
      most₂, eq⟩ :=
    callExtract (bytes := bytes) (cap := cap) (f := fl) (fs := s.fsBase) (now.mapped own build)
      method read write top' yes ((kept (by decide)).trans (none.trans empty)) nonnull
      ((kept (by decide)).trans (slot.trans ptr)) ((kept (by decide)).trans (count.trans len))
      ((kept (by decide)).trans (bound.trans most))
  dsimp only at top₂ base₂ tg₂ lo₂ hi₂ addr₂ length₂ most₂ eq
  have zero : frame sp + 0 = frame sp := BitVec.add_zero _
  replace eq : mem' = storeLE 8 (storeLE 8 heap (frame sp + 8) data) (frame sp + 0)
      (btcdAMD64BuildWitnessProgramBase + 605) := by rw [zero]; exact eq
  subst eq
  have twice : Framed s.mem (storeLE 8 (storeLE 8 heap (frame sp + 8) data) (frame sp + 0)
      (btcdAMD64BuildWitnessProgramBase + 605)) (frame sp) 161 := Framed.write (by decide) now
  have link₁ : readLE (storeLE 8 (storeLE 8 heap (frame sp + 8) data) (frame sp + 0)
      (btcdAMD64BuildWitnessProgramBase + 605)) (frame sp) 8 =
        btcdAMD64BuildWitnessProgramBase + 605 := by
    rw [zero]
    exact Scan.read_eight ..
  obtain ⟨_, ⟨_, args₃, fl₃, mem₃, _⟩, body₃, _, step₃, addr₃, top₃, base₃, tg₃, rfl, lo₃, hi₃,
      version, start, count₃, more, nil, nil', rfl⟩ :=
    Program.extract (f := fl') (fs := s.fsBase) (twice.mapped gap take) split
      (gap.storeField 8 8 (by decide)) (write.field 8 8 (by decide)) top₂ slot₀
      (by rw [link₁]; decide) addr₂ length₂ script spill
      (fun i hi => (twice.byte outside hi).trans (contents i hi)) found
  dsimp only at addr₃ top₃ base₃ tg₃ lo₃ hi₃ version start count₃ more nil nil'
  rw [link₁] at addr₃
  subst addr₃
  have done : Framed s.mem (storeLE 8 (storeLE 8 (storeLE 8 heap (frame sp + 8) data) (frame sp + 0)
      (btcdAMD64BuildWitnessProgramBase + 605)) (frame sp + 8) data) (frame sp) 161 :=
    Framed.write (by decide) twice
  have held {off : Word} (fits : 88 ≤ off.toNat ∧ off.toNat + 8 ≤ 161) :
      readLE (storeLE 8 (storeLE 8 (storeLE 8 heap (frame sp + 8) data) (frame sp + 0)
        (btcdAMD64BuildWitnessProgramBase + 605)) (frame sp + 8) data) (frame sp + off) 8 =
      readLE heap (frame sp + off) 8 :=
    (spared (by decide) fits).trans ((spared (by decide) fits).trans (spared (by decide) fits))
  obtain ⟨last, t, trace, ret, stop, pc', rsp, rbp, g', fs', l, h, zero₁, zero₂, mem'⟩ :=
    storeProgram (f := fl₃) (fs := s.fsBase) (done.mapped own build) method safe read top₃ object
      ((held (by decide)).trans (recv.trans engine)) ((held (by decide)).trans saved)
      ((held (by decide)).trans (link₀.trans (by rw [link]; exact dest))) canonical apart
      ⟨nil, nil'⟩ flag ((done _ _ alone).trans off) away
  have restore : frame sp + 104 = sp + 8 :=
    (BitVec.add_assoc (frame sp) 96 8).symm.trans (congrArg (· + 8) (link sp))
  refine ⟨last, t, ?_, ret, stop, pc', rsp.trans restore, rbp, ?_, fs', ?_, ?_, zero₁, zero₂, _,
    done, ?_⟩
  · have same : (⟨btcdAMD64BuildWitnessProgramBase, s.regs, s.flags, s.mem, s.fsBase⟩ : State) = s
      := by rw [← pc]
    rw [same] at first
    exact ((first.trans (body.tail step)).trans (path.trans (body₃.tail step₃))).trans trace
  · exact g'.trans (tg₃.trans (tg₂.trans (tg'.trans tg)))
  · exact l.trans (lo₃.trans (lo₂.trans (lo'.trans lo)))
  · exact h.trans (hi₃.trans (hi₂.trans (hi'.trans hi)))
  · rw [mem', version, start, count₃, more, most₂]

end BtcLean.Impl.ISA.X86.BuildWitness
