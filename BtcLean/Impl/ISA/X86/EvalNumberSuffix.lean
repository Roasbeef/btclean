import BtcLean.Impl.ISA.X86.EvalNumberStart

/-!
  # Returning after a positive number and OP_NOPs on x86-64

  The checked loop carries the newly allocated byte and stack
  element to the end of the script. The two allocation requests
  come from the first push.

  Checked claims:
  * A positive small integer and up to 201 OP_NOPs return true.
  * The singleton stack holds the independent evaluator's result.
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

/-- The linked interpreter returns true on OP_1 through OP_16 and
at most 201 OP_NOPs. Its singleton contains the encoded number. -/
theorem returns_numberSuffix (limit : count ≤ 201)
    (prog : Program p m base sp fs err canary ret r data stop (op :: List.replicate count 97))
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (env : Positive p live m r base sp low fs err canary n)
    (inputs : NopInputs p live m r base low sp err data (op :: List.replicate count 97).length)
    (runtime : Allocations p live response base low ⟨base, r, f, m, fs⟩) :
    ∃ before after buf fresh,
      Both p live response (base + 1094) low buf fresh ⟨base, r, f, m, fs⟩ before ∧
      firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
      CheckedStep p before after ∧
      Success p live r m low sp fs err ret n buf fresh after := by
  have length : (op :: List.replicate count 97).length = count + 1 := by simp
  obtain ⟨t, buf, fresh, via, byte, alloc, site⟩ :=
    startNumber (f := f) prog (by omega) pos bound opcode env inputs runtime
  obtain ⟨⟨pc, regs, flags, out, seg⟩, run, addr, tls, ⟨top, bp, _⟩, frame, cursor, _⟩ :=
    site.loop prog env.reserved (env.loopAccess pos bound byte alloc) inputs limit
  dsimp only at addr tls top bp frame cursor
  subst pc seg
  have final : readLE out (sp + 184#64) 8 = readLE out (sp + 144#64) 8 := by
    rw [cursor, frame.last, ← length, ← prog.view.distance, BitVec.add_comm, BitVec.sub_add_cancel]
  obtain ⟨before, after, path, dec, step, addr, thread, restored, success, done⟩ :=
    returns_balanced (f := flags) frame.exit top bp final frame.depth
  obtain ⟨main, holds⟩ := clearNumber pos bound env.reserved byte alloc frame.header frame.item
  refine ⟨before, after, buf, fresh, via.append (run.trans path), dec, step, addr, thread,
    restored, success, byte, alloc, ?_⟩
  rw [done]
  exact ⟨main, holds, frame.effects⟩

/-- The returned stack agrees with the base evaluator on this family
for every flag set and signature checker. -/
theorem Success.refinesSuffix {t : State}
    (ok : Success p live r m low sp fs err ret n buf fresh t)
    (flags : Script.Flags) (checker : Script.SignatureChecker)
    (limit : count ≤ 201) (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n) :
    ∃ item, Script.eval flags .base checker 0 (op :: List.replicate count 97) [] = .ok [item] ∧
      Output.Header t.mem (r 7) fresh (fresh + 24) (fresh + 24) ∧
      Output.Holds t.mem fresh buf (buf + 1) item := by
  obtain ⟨_, _, _, _, _, _, header, holds, _⟩ := ok
  exact ⟨_, Spend.eval_numberSuffix flags checker limit pos bound opcode, header, holds⟩


end BtcLean.Impl.ISA.X86.Eval.Numeric
