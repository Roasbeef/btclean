import BtcLean.Impl.ISA.RV64.BuildWitness

/-!
  # The RV64 witness helper returns a nil error

  On a script outside the witness template the linked recognizer
  returns false. If the P2SH marker and saved witness byte are
  both clear, the helper returns without any external call.

  Checked claims:
  * A zero presence byte leads to the checked return with both
    error words zero.
  * Only the linked witness builder and recognizer need to be
    mapped. The helper preserves the constructor's link and every
    byte outside its frame and outgoing argument slots.
-/

namespace BtcLean.Impl.ISA.RV64.BuildWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word errorType)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m heap : Memory} {sp vm data ra : Word}
  {bytes : List UInt8}

open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old g cap : Word} {respond : State → Option State}
  {s t : State}

/-- The non-error path requires the builder and the recognizer. -/
def CheckImage (p : Permissions) (live : Word → Prop) (m : Memory) (old : Word) : Prop :=
  Loaded live old m btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram
    (TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size) ∧
  Loaded live old m btcdRV64IsWitnessProgramBase btcdRV64IsWitnessProgram
    (TextAccess p btcdRV64IsWitnessProgramBase btcdRV64IsWitnessProgram.size)

/-- The nil-error epilogue restores the link and stack pointer and
returns zero in both interface registers. -/
theorem leaveNil (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (ex : TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (stack : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64BuildWitnessProgramBase + 474, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 88 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = 0 ∧ t.regs 11 = 0) := by
  have ex₁ : Need (some p)
      (fun p => TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [stack, saved]
  exact ⟨link, even, rfl, trivial⟩

/-- The empty witness case returns both error words nil and preserves
the caller's link and all memory outside the designated spill area. -/
theorem returns_absent
    (env : Setup p live old m) (parser : ParserImage p live m old g)
    (ctx : ParseInput p live m old g data cap bytes) (image : CheckImage p live m old)
    (free : StackClear live old) (kept : Preserved live old 296 m s.mem)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (plain : readLE s.mem (vm + 82) 1 = 0)
    (entry : s.pc = btcdRV64BuildWitnessProgramBase) (stack : s.regs 2 = old)
    (thread : s.regs 27 = g) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (dst : s.regs 10 = vm) (ptr : s.regs 14 = data) (len : s.regs 15 = word bytes.length)
    (witness : s.regs 17 = 0) (absent : Script.witnessProgram? bytes = none) :
    Returns p s (fun t =>
      t.pc = s.regs 1 ∧ t.regs 2 = old ∧ t.regs 27 = s.regs 27 ∧
      t.regs 10 = 0 ∧ t.regs 11 = 0 ∧ Framed s.mem t.mem (frame old) 153 ∧
      readLE t.mem old 8 = readLE s.mem old 8) := by
  obtain ⟨pc, rs, out⟩ := s
  dsimp only at entry stack thread even dst ptr len witness kept plain
  subst pc vm
  obtain ⟨read, write, aligned, guard, room, bound, readable, apart, contents⟩ :=
    testResources env parser ctx free kept stack thread
  have build := image.1.after kept
  have test := image.2.after kept
  have safe := separate (free _ _ build.2.2.1 build.2.2.2)
  have gap := separate (free _ _ test.2.2.1 test.2.2.2)
  obtain ⟨⟨pc, args, heap⟩, first, dest, link, top, tg, addr, length, _, saved⟩ :=
    callTestWith false build.1 build.2.1 safe write aligned (stack.trans (caller old).symm)
      guard room witness
  dsimp only at dest link top tg addr length saved
  subst pc
  have valid := Spend.rvSlot (off := 8) (n := 8) write aligned (by decide) (by decide) (by decide)
  obtain ⟨before, ⟨pc, regs, mem⟩, body, _, step, back, rsp, tls, no, same⟩ :=
    returns_none (saved.1.mapped gap test.1) test.2.1 (gap.storeField 8 8 (by decide)) valid top
      (by rw [link]; decide +kernel) (addr.trans ptr) (length.trans len) bound readable
      (apart.storeField 8 8 (by decide))
      (fun i hi => (saved.1.byte apart hi).trans (contents i hi)) absent
  dsimp only at back rsp tls no same
  rw [link] at back
  subst pc mem
  have now := saved.afterTest data
  have code := now.1.mapped safe build.1
  have marker : DataAccess p.readable (rs 10 + 82) 1 :=
    ⟨Nat.mod_one _, engine.1.2.1.field 82 1 (by decide)⟩
  have unset := (now.1 _ _ ((separate clear).field 82 1 (by decide))).trans plain
  obtain ⟨⟨pc, regs', mem⟩, path, next, stack', tg', eq⟩ :=
    witnessBranch code build.2.1 read aligned rsp no now.2.2.2.1 marker unset now.2.2.2.2
  dsimp only at next stack' tg' eq
  change pc = btcdRV64BuildWitnessProgramBase + 474 at next
  subst pc mem
  have slot : DataAccess p.readable (frame old) 8 :=
    ⟨aligned, by simpa using read.field 0 8 (by decide)⟩
  obtain ⟨last, t, trace, ret, done, pc, sp, g, mem, nil, zero⟩ :=
    leaveNil code build.2.1 stack' now.2.1 even slot
  apply Returns.prepend (first.trans ((body.tail step).trans path))
  refine ⟨last, t, trace, ret, done, pc, sp.trans (caller old),
    g.trans (tg'.trans (tls.trans tg)), nil, zero, ?_⟩
  rw [mem]
  exact ⟨now.1, by simpa only [caller] using now.2.2.1⟩

end BtcLean.Impl.ISA.RV64.BuildWitness
