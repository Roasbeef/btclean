import BtcLean.Impl.ISA.X86.EvalNumberFrame

/-!
  # Entering the x86-64 count loop after a positive push

  The first opcode passes the checked reader, serializer and move
  helper. The remaining bytes need no extra allocation.

  Checked claims:
  * After the first stack limit check the count is zero and the
    script cursor points to the remaining bytes.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Numeric

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Copy (LoopAccess ItemFrame ItemSite NopInputs)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {r regs : Nat → Word}
  {f : Flags} {m heap out : Memory} {base low sp fs err canary ret data stop buf fresh : Word}
  {n count : Nat} {op : UInt8} {tail : List UInt8} {response : State → Option State}

/-- A leading positive constant reaches the position update with
its value in a fresh singleton stack, before any suffix executes. -/
theorem startNumber
    (prog : Program p m base sp fs err canary ret r data stop (op :: tail))
    (small : (op :: tail).length ≤ 10000)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (env : Positive p live m r base sp low fs err canary n)
    (inputs : NopInputs p live m r base low sp err data (op :: tail).length)
    (runtime : Allocations p live response base low ⟨base, r, f, m, fs⟩) :
    ∃ t buf fresh,
      Both p live response (base + 1094) low buf fresh ⟨base, r, f, m, fs⟩ t ∧
      Number.Allocation live p buf ∧ StackMove.Allocation (owned live buf) p fresh ∧
      ItemSite (fun mem => Output.Holds mem fresh buf (buf + 1) (Script.ScriptNum.encode n))
        p live r m base low sp fs err ret data stop fresh 0 t := by
  obtain ⟨_, ⟨pc, rs, flags, mem, seg⟩, run, decoded, frame, exit, count⟩ :=
    firstTokenCount (f := f) prog small (.inr (by omega))
  have ⟨site, tls, ⟨top, bp, obj⟩, ok, _, code, ⟨_, noData, _⟩, _, active, _, _, stack, ver, _⟩ :=
    decoded
  dsimp only at site tls top bp obj ok code noData active stack ver frame exit count
  subst pc seg
  obtain ⟨table, number, move, empty⟩ := env.afterRead run frame prog.caller.2.2.1 exit.safe
  rw [opcode] at code
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at noData
  obtain ⟨regs, fl, branch, opReg, stackReg, frameReg, scriptReg⟩ :=
    dispatchNumber (f := flags) bound exit bp ok ver active code noData
  obtain ⟨ys, g, out, buf, fresh, path, saved, byte, alloc, header, item, kept, later⟩ :=
    pushAtLimit (canary := canary) (f := fl) (response := response)
      pos bound exit env.reserved (stackReg.trans top) (frameReg.trans bp) opReg table
      env.read env.depth env.write
      ⟨number.code, number.alloc, number.exec, number.entry, number.stack, number.aligned,
       number.frame, number.read, number.write, number.link, number.key, number.output⟩ env.safe
      ⟨move.code, move.alloc, move.exec, move.entry, move.stack, move.aligned, move.frame,
       move.read, move.write, move.link, move.key, move.output, move.source⟩ empty stack
      (fun s path => runtime.1 s ((run.trans branch).trans path))
      (fun b s via => runtime.2 b s (via.prepend (run.trans branch)))
  have via := path.prepend (run.trans branch)
  obtain ⟨loop, cursor, cnt⟩ :=
    numberFrame decoded count frame later
      (via.mapped prog.reader.code prog.reader.exec inputs.reader)
      env.reserved env.depth kept header item
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have body := region_mapped later.image 0 2048
  have ex := region_span later.exec fits
  rw [BitVec.add_zero, ← body_eq] at body ex
  have endAlt : readLE out (sp + 328#64) 8 = 0 + BitVec.ofNat 64 (24 * 0) := later.last
  have fp := saved.2.2.1.trans (frameReg.trans bp)
  obtain ⟨_, t, test, next, memory, fsEq, keep⟩ :=
    limit (n := 1) (fs := fs) (f := g) body fp prog.access move.output.2.1 loop.stack
      header.1 header.2.1 later.alt endAlt (by decide) (by decide)
      (later.exec.2 8016 (by decide +kernel)).1 ex
  rw [ite_eq_right (by decide)] at next
  refine ⟨t, buf, fresh, via.append test, byte, alloc, next, fsEq,
    ⟨(keep 4 (by decide)).trans (saved.2.1.trans (stackReg.trans top)),
      (keep 5 (by decide)).trans fp,
      (keep 12 (by decide)).trans (saved.2.2.2.1.trans (scriptReg.trans obj))⟩, ?_⟩
  rw [memory]
  exact ⟨loop, cursor, cnt⟩


end BtcLean.Impl.ISA.X86.Eval.Numeric
