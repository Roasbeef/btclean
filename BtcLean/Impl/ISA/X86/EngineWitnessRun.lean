import BtcLean.Impl.ISA.X86.EngineWitnessResume
import BtcLean.Impl.ISA.X86.BuildWitnessAbsent

/-!
  # The x86-64 constructor resumes when the witness is empty

  The constructor reuses its parser stack and live locking bytes
  for the nested witness check. This path needs only the two
  helper images because it never constructs an error.

  Checked claims:
  * With a clear script-hash marker, no witness program and an
    empty witness, the helper returns nil through its own RET.
  * The constructor reloads the original engine, retaining both
    empty stacks and all script data at tokenizer setup.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded roots withObject SliceAt)
open BtcLean.Impl.ISA.X86.BuildWitness (frame)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap out model : Memory}
  {r : Nat → Word} {s t : State} {f : Flags} {respond : State → Option State}
  {sp fs vm pair script len cap main alt : Word} {sig pk : List UInt8}

/-- The constructor reaches tokenizer setup on the original
unmarked engine after the helper returns a nil error. -/
theorem WitnessCall.resume
    (call : WitnessCall sp fs vm r script len cap 0 s)
    (data : FrameData p live sp vm pair m r script len cap
      (stacksModel vm pair len r main alt) s.mem)
    (plain : readLE s.mem (vm + 82) 1 = 0)
    (env : Setup p live sp m) (image : ParserImage p live m sp (r 14))
    (free : StackClearAt true live sp) (engine : Clear sp vm 440) (array : Clear sp pair 48)
    (first : Allocated p (roots live vm pair) sp main (24 * 1003))
    (second : Allocated p (withObject (roots live vm pair) main (24 * 1003)) sp alt (24 * 1000))
    (ctx : ParseInput p live m sp (r 14) (r 0) (r 1) pk)
    (size : r 3 = word pk.length) (absent : Script.witnessProgram? pk = none)
    (build : Loaded live sp m btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram
      (UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size))
    (test : Loaded live sp m btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram
      (UserSpan p.executable btcdAMD64IsWitnessProgramBase btcdAMD64IsWitnessProgram.size)) :
    CheckedArrives p s (AtTokenizer p live sp fs vm pair m r script len cap main alt) := by
  obtain ⟨pc, stack, bp, g, seg, lo, hi, dest, vmReg, _, _, _, ptr, length, _, zero⟩ := call
  have room : (readLE s.mem (s.regs 14 + 16) 8).toNat < sp.toNat := by
    rw [g, data.kept _ _ image.guard image.apart]
    have guard := image.room
    have low := ctx.access.layout.read.1
    have eq := congrArg BitVec.toNat (child_top sp)
    rw [BitVec.toNat_add] at eq
    change ((child sp).toNat + 232) % 2 ^ 64 = sp.toNat at eq
    omega
  have allowed : UserSpan p.readable vm 440 := data.engine.1.2.1
  have scriptRead : UserSpan p.readable (r 0) pk.length :=
    ⟨ctx.backing.1, fun i hi => (ctx.access.lookup i hi).2.2.1.2 i hi⟩
  obtain ⟨before, ⟨addr, regs, flags, heap, tls⟩, run, _, ret, target, top, base, thread,
      segment, l, u, nil, _, keep⟩ :=
    BuildWitness.returns_absent pc stack dest vmReg ptr (length.trans size)
      (by have := ctx.fits; omega) absent plain zero (build.after data.kept).1 build.2.1
      (test.after data.kept).1 test.2.1 (witnessAccess ctx.access.layout.read env.read)
      (witnessAccess ctx.access.layout.write env.write) (by rw [g]; exact ctx.access.guard) room
      (allowed.field 82 1 (by decide)) (engine.witness.field 82 1 (by decide)) scriptRead
      (free _ _ ctx.backing ctx.outside.1).clear.witness
      (fun i hi => (data.kept.byte ctx.backing ctx.outside.1 hi).trans (ctx.contents i hi))
  dsimp only at target top base thread segment l u nil keep
  subst addr tls
  have next := data.afterWitness free engine array keep
  have executable := (env.after next.kept).engine
  obtain ⟨_, t, steps, here, pos, rbp, tg, fs', low, high, recv, mem⟩ :=
    resumeWitness (fs := s.fsBase) (f := flags) executable.1 executable.2.1 env.read top nil
      next.vmSlot
  exact ⟨by rw [pc]; decide, t, (run.tail ret).trans steps, here, pos,
    rbp.trans (base.trans bp), tg.trans (thread.trans g), fs'.trans seg, low.trans (l.trans lo),
    high.trans (u.trans hi), recv, first, second, by rw [mem]; exact next⟩

end BtcLean.Impl.ISA.X86.NewEngine
