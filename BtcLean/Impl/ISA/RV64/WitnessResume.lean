import BtcLean.Impl.ISA.RV64.WitnessReach

/-!
  # Preserving the original program across the allocation

  The reply must protect the code, input bytes, vector and frame.
  The allocator can use its own stack below the active frame.

  Checked claims:
  * The original witness bytes remain readable at the continuation.
  * All allocation replies meeting the contract lead to the exact copy
    and a successful return.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.Witness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

variable {live : Word → Prop} {k : Nat} {program : List UInt8} {call back : State}

/-- Every permitted allocation response supplies the still-live source,
spills, null header and register values needed to finish the call. -/
theorem resume (env : Inputs p live m base sp guard data stop r bytes)
    (ok : BtcLean.Script.witnessProgram? bytes = some (k, program))
    (pending : Pending r call.regs sp guard (data + 2) program.length)
    (writes : Writes r m call.mem sp guard k) (link : call.regs 1 = base + 248)
    (reply : GetOp.Resumes live call back)
    (fresh : Heap.Fresh live p.readable p.writable 0 0 (back.regs 10) program.length) :
    Returns p back (Copied r back.mem live (back.regs 10) program) := by
  obtain ⟨view, span, hold, gap, separate⟩ := env.script
  obtain ⟨len, drop, pos, _, _⟩ := range ok
  have src := (writes.program view gap separate).drop (k := 2) (by omega)
  rw [drop] at src
  have read : Span p.readable (data + 2) program.length := span.field 2 _ (by omega)
  have keep : Span live (data + 2) program.length := hold.field 2 _ (by omega)
  have bytesAt : ScriptRange back.mem (data + 2) stop program :=
    src.after fun i hi => reply.2.2 _ (keep.2 i hi)
  have text := env.dest.text.2.1
  have code := writes.mapped env.code.2 env.version.2.2.1 env.code.1
  have empty : readLE back.mem (r 12) 8 = 0 := by
    have protectedStart : Span live (r 12) 8 := by
      simpa using env.dest.output.2.2.2.field 0 8 (by decide)
    have frame : DisjointRead sp 96 (r 12) 8 := by
      simpa using env.dest.frame.2.2.2.flip.field 0 8 (by decide)
    have version : DisjointRead (r 11) 4 (r 12) 8 := by
      simpa using env.empty.2.flip.field 0 8 (by decide)
    rw [reply.2.2.read protectedStart, writes.read frame version, env.empty.1]
  have spills : Spills r back.mem sp (readLE back.mem guard 8) := by
    rw [reply.2.2.read env.dest.key.2.1, writes.read env.key.1 env.key.2]
    exact (writes.spills env.version.2.2.2).after fun i _ fit =>
      reply.2.2.read (env.dest.frame.2.1.field i 8 fit)
  have result := afterNew (reply.2.2.mapped text code) env.dest env.caller.2.1 env.caller.2.2
    spills (pending.resume reply) bytesAt (by omega) read keep rfl fresh empty
  rw [← link, ← reply.1] at result
  exact result

end BtcLean.Impl.ISA.RV64.Verify.Witness
