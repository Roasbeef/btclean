import BtcLean.Impl.ISA.X86.EvalPayloadResult

/-!
  # Continuing x86-64 EvalScript after stack insertion

  The stack helper has returned to the interpreter after a push.
  The remaining interpreter path has one external response.

  Checked claims:
  * At depths up to 1,000, balanced conditionals let cleanup proceed.
  * Sized delete releases the reader buffer at its actual capacity.
  * The interpreter restores its caller through the checked RET.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open GetOp (newPC deletePC UserPermit)
open Numeric (LiveExit)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base sp low fs err ret data stop canary buf a : Word}
  {op : UInt8} {tail rest : List UInt8} {token : Script.Token} {n k : Nat}
  {s t u : State} {response : State → Option State}

variable {ptr bias fn fresh : Word} {bytes : List UInt8}

open StackCopy (DataAllocation withHeader)
open Numeric (pushLink pushLink_read)

private theorem callerAfterWith {keep : Word → Prop}
    (protect : ∀ a j, Span live a j → DisjointRead (low + 16) 112 a j → Span keep a j)
    (env : Inputs p live m r base sp low fs err canary data k)
    (saved : Retained p heap sp fs ret r)
    (kept : Heap.Preserved keep (sp - 8) 8 heap out) :
    Retained p out sp fs ret r := by
  have prior {a : Word} {j : Nat} (span : Span live a j) (gap : DisjointRead low 136 a j) :
      readLE out a j = readLE heap a j :=
    kept _ _ (protect a j span (gap.storeField 16 112 (by decide))) (linkAway env.copy.depth gap)
  have same (off : Word) (fits : off.toNat + 8 ≤ 1856) :
      readLE out (sp + off) 8 = readLE heap (sp + off) 8 := by
    simpa using prior (env.reserved.frame.field off.toNat 8 fits)
      ((above env.copy.depth).field off.toNat 8 fits)
  exact saved.after (fun off _ hi => same off (by omega))
    (prior env.copy.key.1 env.copy.key.2.2.2.1)
    (same _ (by decide))

/-- After the release, all live caller slots retain their latest contents. -/
theorem callerAfter (env : Inputs p live m r base sp low fs err canary data k)
    (saved : Retained p heap sp fs ret r)
    (kept : Heap.Preserved (retained live low fresh ptr n) (sp - 8) 8 heap out) :
    Retained p out sp fs ret r := by
  exact callerAfterWith (fun _ _ => retainPrior fresh ptr n) env saved kept

/-- The checked release and ABI response preserve the linked body. -/
theorem ViaDelete.mapped {code : Array (BitVec 8)}
    (via : ViaDelete p live response base sp buf n s t)
    (mapped : Mapped a code s.mem) (exec : UserSpan p.executable a code.size)
    (span : Span live a code.size) : Mapped a code t.mem := by
  obtain ⟨_, ask, _, reply⟩ := via
  exact reply.2.2.2.2.mapped span (preserve ask.1 mapped exec)

/-- Reaching the position increment with a balanced, exhausted script
lets the interpreter report success, release the reader and return. -/
theorem finishAfterLimit {site : Word} {keep : Word → Prop}
    (protect : ∀ a j, Span live a j → DisjointRead (low + 16) 112 a j → Span keep a j)
    (env : Inputs p live m r base sp low fs err canary data k)
    (frame : ExitFrame p heap base sp fs ret err r)
    (mapped : Mapped base coreAMD64EvalScript out)
    (del : Mapped (deletePC (base + 0xd3b0)) coreAMD64SizedDelete out)
    (saved : Retained p out sp fs ret r)
    (slot : readLE out (sp + 152#64) 8 = err) (one : readLE out (sp + 66#64) 1 = 1)
    (alt : readLE out (sp + 320#64) 8 = 0) (last : readLE out (sp + 328#64) 8 = 0)
    (balanced : (readLE out (sp + 96#64) 4).truncate 32 = 0)
    (final : readLE out (sp + 184#64) 8 = readLE out (sp + 144#64) 8)
    (checked : ∃ t, CheckedTrace p ⟨site, regs, f, out, fs⟩ t ∧
      t.pc = base + 723 ∧ t.fsBase = fs ∧ t.mem = out ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840)
    (start : readLE out (sp + 288#64) 8 = buf) (nonnull : buf ≠ 0)
    (cap : readLE out (sp + 304#64) 8 = buf + word n)
    (runtime : Releases p keep response base sp buf n ⟨site, regs, f, out, fs⟩) :
    ∃ back, ViaDelete p keep response base sp buf n ⟨site, regs, f, out, fs⟩ back ∧
      Returns p back (fun t =>
        t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = 1 ∧
        Heap.Preserved keep (sp - 8) 8
          (reportSuccess (increment out sp) err) t.mem) := by
  obtain ⟨⟨pc, rs, flags, mem, seg⟩, path, dest, tls, same, cur, fp⟩ :=
    checked
  dsimp only at dest tls same cur fp
  subst pc seg mem
  obtain ⟨_, t, run, ok⟩ :=
    reportBalanced (f := flags) (fs := fs) mapped frame.exec frame.access frame.write
      slot one start alt last frame.out cur fp final balanced
  have limit : readLE (reportSuccess (increment out sp) err) (sp + 304#64) 8 = buf + word n :=
    (final_read (DisjointRead.atOffsets sp (by decide))
      (fun h => (frame.out h).2.field 304 8 (by decide))).trans cap
  obtain ⟨⟨pc, rs', g, mem, seg⟩, via, addr, tls, _, fp', yes, kept⟩ :=
    release mapped frame.exec del env.release.2.2 frame.access env.copy.depth env.copy.aligned
      env.copy.read env.copy.write (path.trans run) ok nonnull limit runtime
  dsimp only at addr tls fp' yes kept
  subst pc seg
  have span := protect _ _ env.reserved.image
    (Output.narrow (textAway env.copy.write frame.exec) (by decide))
  have image := via.mapped mapped frame.exec span
  have code := region_mapped image 0 2048
  have ex := region_span frame.exec (show 0 + 2048 ≤ coreAMD64EvalScript.size by decide +kernel)
  rw [BitVec.add_zero, ← body_eq] at code ex
  have caller := callerAfterWith protect env (retainedAfter frame saved) kept
  obtain ⟨before, after, steps, dec, step, ret', key, regs', answer, eq⟩ :=
    retireAfter (f := g) true code frame.access frame.stack caller fp' yes ex
  exact ⟨_, via, before, after, steps, dec, step, ret', key, regs', answer, eq.symm ▸ kept⟩

/-- With an empty alternate stack, the last push passes the limit check
at any depth up to 1,000. The caller releases the reader at its capacity
and returns success with its protected storage and registers intact. -/
theorem finishBounded {count : Nat} {limit : Word} {keep : Word → Prop}
    (protect : ∀ a j, Span live a j → DisjointRead (low + 16) 112 a j → Span keep a j)
    (env : Inputs p live m r base sp low fs err canary data k)
    (frame : ExitFrame p heap base sp fs ret err r)
    (mapped : Mapped base coreAMD64EvalScript out)
    (del : Mapped (deletePC (base + 0xd3b0)) coreAMD64SizedDelete out)
    (saved : Retained p out sp fs ret r)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840) (stack : regs 3 = r 7)
    (slot : readLE out (sp + 152#64) 8 = err) (one : readLE out (sp + 66#64) 1 = 1)
    (alt : readLE out (sp + 320#64) 8 = 0) (last : readLE out (sp + 328#64) 8 = 0)
    (active : (readLE out (sp + 112#64) 4).truncate 32 = -1)
    (balanced : (readLE out (sp + 96#64) 4).truncate 32 = 0)
    (final : readLE out (sp + 184#64) 8 = readLE out (sp + 144#64) 8)
    (header : Output.Header out (r 7) fresh (fresh + word (24 * count)) limit)
    (bound : count ≤ 1000)
    (start : readLE out (sp + 288#64) 8 = buf) (nonnull : buf ≠ 0)
    (cap : readLE out (sp + 304#64) 8 = buf + word n)
    (runtime : Releases p keep response base sp buf n
      ⟨base + 1094 + 1017, regs, f, out, fs⟩) :
    ∃ back, ViaDelete p keep response base sp buf n
        ⟨base + 1094 + 1017, regs, f, out, fs⟩ back ∧
      Returns p back (fun t =>
        t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = 1 ∧
        Heap.Preserved keep (sp - 8) 8
          (reportSuccess (increment out sp) err) t.mem) := by
  obtain ⟨t, path, dest, tls, same, _, cur, fp⟩ :=
    Eval.Copy.passBounded (f := f) (fs := fs) mapped frame.exec frame.access frame.write
      alt last top bp stack env.copy.output.2.1 header bound active
  exact finishAfterLimit protect env frame mapped del saved slot one alt last balanced final
    ⟨t, path, dest, tls, same, cur, fp⟩ start nonnull cap runtime

/-- The final push runs the stack limit check, updates the opcode
position and optional status, passes the original reader allocation
to delete and returns success to the caller. -/
theorem finish (env : Inputs p live m r base sp low fs err canary data k)
    (frame : ExitFrame p heap base sp fs ret err r)
    (mapped : Mapped base coreAMD64EvalScript out)
    (del : Mapped (deletePC (base + 0xd3b0)) coreAMD64SizedDelete out)
    (saved : Retained p out sp fs ret r)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840) (stack : regs 3 = r 7)
    (slot : readLE out (sp + 152#64) 8 = err) (one : readLE out (sp + 66#64) 1 = 1)
    (alt : readLE out (sp + 320#64) 8 = 0) (last : readLE out (sp + 328#64) 8 = 0)
    (active : (readLE out (sp + 112#64) 4).truncate 32 = -1)
    (balanced : (readLE out (sp + 96#64) 4).truncate 32 = 0)
    (final : readLE out (sp + 184#64) 8 = readLE out (sp + 144#64) 8)
    (header : Output.Header out (r 7) fresh (fresh + 24) (fresh + 24))
    (start : readLE out (sp + 288#64) 8 = buf) (nonnull : buf ≠ 0)
    (cap : readLE out (sp + 304#64) 8 = buf + word n)
    (runtime : Releases p (retained live low fresh ptr n) response base sp buf n
      ⟨base + 1094 + 1017, regs, f, out, fs⟩) :
    ∃ back, ViaDelete p (retained live low fresh ptr n) response base sp buf n
        ⟨base + 1094 + 1017, regs, f, out, fs⟩ back ∧
      Returns p back (fun t =>
        t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = 1 ∧
        Heap.Preserved (retained live low fresh ptr n) (sp - 8) 8
          (reportSuccess (increment out sp) err) t.mem) := by
  have path := Eval.Copy.passLimit (f := f) (fs := fs) mapped frame.exec frame.access frame.write
    alt last top bp stack env.copy.output.2.1 header active
  exact finishAfterLimit (fun _ _ => retainPrior fresh ptr n) env frame mapped del saved
    slot one alt last balanced final path start nonnull cap runtime

end BtcLean.Impl.ISA.X86.Eval.Payload
