import BtcLean.Impl.ISA.RV64.BuildWitnessAbsent
import BtcLean.Impl.ISA.RV64.BuildWitnessNative

/-!
  # The RV64 witness helper accepts a native witness program

  This module joins the calls of the witness helper for a locking script that
  is a witness program, with an empty unlocking script.

  Checked claims:
  * The helper returns both error words nil and restores the caller's link.
  * Its only writes outside its stack space store the version and the program
    in the engine. The presence of a witness does not matter.
-/

namespace BtcLean.Impl.ISA.RV64.BuildWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {old g data cap vm : Word}
  {bytes program : List UInt8} {ver : Nat} {present : Bool} {s : State}

/-- The code that takes a witness program apart is also loaded. -/
def NativeImage (p : Permissions) (live : Word → Prop) (m : Memory) (old : Word) : Prop :=
  CheckImage p live m old ∧
  Loaded live old m btcdRV64ExtractWitnessProgramInfoBase btcdRV64ExtractWitnessProgramInfo
    (TextAccess p btcdRV64ExtractWitnessProgramInfoBase btcdRV64ExtractWitnessProgramInfo.size)

/-- On a native witness program with an empty unlocking script, the helper stores
the version and the program in the engine and returns a nil error. -/
theorem returns_native
    (env : Setup p live old m) (parser : ParserImage p live m old g)
    (ctx : ParseInput p live m old g data cap bytes) (image : NativeImage p live m old)
    (free : StackClear live old) (kept : Preserved live old 296 m s.mem)
    (engine : Allocated p live old vm 440) (clear : Clear old vm 440)
    (entry : s.pc = btcdRV64BuildWitnessProgramBase) (stack : s.regs 2 = old)
    (thread : s.regs 27 = g) (even : s.regs 1 &&& ~~~1 = s.regs 1)
    (dst : s.regs 10 = vm) (empty : s.regs 12 = 0)
    (ptr : s.regs 14 = data) (len : s.regs 15 = word bytes.length) (room : s.regs 16 = cap)
    (nonnull : data ≠ 0) (witness : s.regs 17 = if present then 1 else 0)
    (found : Script.witnessProgram? bytes = some (ver, program)) :
    Returns p s (fun t =>
      t.pc = s.regs 1 ∧ t.regs 2 = old ∧ t.regs 27 = s.regs 27 ∧
      t.regs 10 = 0 ∧ t.regs 11 = 0 ∧
      ∃ mid, Framed s.mem mid (frame old) 153 ∧ readLE mid old 8 = readLE s.mem old 8 ∧
        t.mem = stored mid vm (word ver) (data + 2) (word program.length) (cap + -2)) := by
  obtain ⟨pc, rs, out⟩ := s
  dsimp only at entry stack thread even dst empty ptr len room witness kept
  subst pc vm
  obtain ⟨read, write, aligned, guard, space, bound, readable, apart, contents⟩ :=
    testResources env parser ctx free kept stack thread
  have build := image.1.1.after kept
  have test := image.1.2.after kept
  have take := image.2.after kept
  have safe := separate (free _ _ build.2.2.1 build.2.2.2)
  have gap := separate (free _ _ test.2.2.1 test.2.2.2)
  have hole := separate (free _ _ take.2.2.1 take.2.2.2)
  obtain ⟨⟨pc, args, heap⟩, first, ⟨dest, link, top, tg, addr, length, _, saved⟩,
      sig, pk, size, most⟩ :=
    callTestSlots present build.1 build.2.1 safe write aligned (stack.trans (caller old).symm)
      guard space witness
  dsimp only at dest link top tg addr length saved sig pk size most
  subst pc
  have valid := Spend.rvSlot (off := 8) (n := 8) write aligned (by decide) (by decide) (by decide)
  obtain ⟨before, ⟨pc, regs, mem⟩, body, _, step, back, rsp, tls, yes, same⟩ :=
    Program.isProgram (saved.1.mapped gap test.1) test.2.1 (gap.storeField 8 8 (by decide)) valid
      top (by rw [link]; decide +kernel) (addr.trans ptr) (length.trans len) readable
      (apart.storeField 8 8 (by decide))
      (fun i hi => (saved.1.byte apart hi).trans (contents i hi)) found
  dsimp only at back rsp tls yes same
  rw [link] at back
  subst pc mem
  have now := saved.afterTest data
  have code := now.1.mapped safe build.1
  obtain ⟨⟨pc, regs', mem⟩, path, next, link', top', tg', addr', length', room', eq⟩ :=
    callExtract (bytes := bytes) (cap := cap) code build.2.1 read aligned rsp yes
      (by simp (disch := decide) only [DisjointRead.read_field, sig, empty]) nonnull
      (by simp (disch := decide) only [DisjointRead.read_field, pk, ptr])
      (by simp (disch := decide) only [DisjointRead.read_field, size, len])
      (by simp (disch := decide) only [DisjointRead.read_field, most, room])
  dsimp only at next link' top' tg' addr' length' room' eq
  subst pc mem
  obtain ⟨before', ⟨pc, last, mem⟩, body', _, step', back', rsp', tls', v, start, count, more,
      zero, zero', same'⟩ :=
    Program.extract (now.1.mapped hole take.1) take.2.1 (hole.storeField 8 8 (by decide)) valid
      top' (by rw [link']; decide +kernel) addr' length' readable
      (apart.storeField 8 8 (by decide))
      (fun i hi => (now.1.byte apart hi).trans (contents i hi)) found
  dsimp only at back' rsp' tls' v start count more zero zero' same'
  rw [link'] at back'
  subst pc mem
  have done := now.afterTest data
  have code' := done.1.mapped safe build.1
  have inside := separate clear
  have self : Span live btcdRV64Barrier 4 := env.protectedFlag
  obtain ⟨final, t, trace, ret, stop, pc, sp, g', nil, nil', eq⟩ :=
    storeProgram code' build.2.1 (engine.apart build.2.2.1) read aligned rsp' engine.2.1
      engine.2.2.1 done.2.2.2.1 done.2.1 even
      (by simpa using inside.flip.field 0 8 (by decide)) ⟨zero, zero'⟩ env.flag
      (by
        rw [done.1 _ _ (separate (free _ _ self env.separate)), kept _ _ self env.separate]
        exact env.disabled)
      (engine.apart self)
  apply Returns.prepend (first.trans ((body.tail step).trans (path.trans (body'.tail step'))))
  refine ⟨final, t, trace, ret, stop, pc, sp.trans (caller old),
    g'.trans (tls'.trans (tg'.trans (tls.trans tg))), nil, nil', _, done.1,
    by simpa only [caller] using done.2.2.1, ?_⟩
  rw [eq, v, start, count, more, room']

end BtcLean.Impl.ISA.RV64.BuildWitness
