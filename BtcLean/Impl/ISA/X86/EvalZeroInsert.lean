import BtcLean.Impl.ISA.X86.EvalZeroFirst
import BtcLean.Impl.ISA.X86.EvalInitialZero

/-!
  # Inserting the first empty item in x86-64 EvalScript

  With MINIMALDATA off, the interpreter dispatches every push opcode
  through OP_PUSHDATA4 to the copy helper. The helper allocates only the
  first header when the reader returns a zero-length payload.

  Checked claims:
  * All encodings of an empty first push reach the checked position update.
  * The first occupied slot and temporary reader remain null at the advanced cursor.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Sequence

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m : Memory} {f : Flags}
  {r : Nat → Word} {base sp low fs err canary ret data stop : Word}
  {op : UInt8} {tail rest : List UInt8} {response : State → Option State}

/-- An empty first push allocates one occupied null header. The cursor
at the position update has skipped the actual opcode and length field. -/
theorem beginZeroPush
    (prog : Program p m base sp fs err canary ret r data stop (op :: tail))
    (env : Inputs p live m r base sp low fs err canary data (op :: tail).length)
    (empty : Output.Header m (r 7) 0 0 0)
    (apart : Eval.Outside err (r 9) (r 7) 24)
    (small : (op :: tail).length ≤ 10000) (off : (r 2).truncate 32 &&& 64 = 0)
    (push : op.toNat ≤ 78) (parse : Script.Token.read op tail = some (⟨op, []⟩, rest))
    (runtime : StackCopy.Runtime p live response (base + 1094 + -0x677e6) (low + 16)
      ⟨base, r, f, m, fs⟩) :
    ∃ array s, Eval.Copy.Via p live response (base + 1094) low array ⟨base, r, f, m, fs⟩ s ∧
      AfterZero p live r m low sp fs err ret stop array (base + 723)
        (data + word (⟨op, []⟩ : Script.Token).byteSize) s ∧
      ExitFrame p s.mem base sp fs ret err r := by
  obtain ⟨_, ⟨pc, rs, flags, mem, seg⟩, run, addr, tls, ⟨top, bp, obj⟩, frame, init, item, ok,
      active, code, cursor⟩ :=
    firstZero (f := f) prog env empty apart small off parse
  dsimp only at addr tls top bp obj frame init item ok active code cursor
  subst pc seg
  have image := preserve run prog.ready.text prog.ready.exec
  have key := env.copy.key
  have ⟨_, safe, outside, _, _, link, _⟩ := prog.caller
  have resources := env.copy.after run
    ((frame.prior _ _ ⟨key.1, key.2.2.2⟩ safe).trans (pending_read m outside))
  obtain ⟨_, g, branch, cur, fp, script, mapped, ex, _⟩ :=
    Payload.dispatch (token := ⟨op, []⟩) (limit := 0) (buf := 0) (f := flags)
      image prog.ready.exec prog.access resources top bp ok frame.version active code push
      ⟨item, by simp⟩ (Nat.zero_le _)
  have path := run.trans branch
  obtain ⟨⟨pc, rs', flags', out, seg⟩, array, via, addr, tls, top', bp', saved, script', alloc,
      vector, header, keep⟩ :=
    Eval.Copy.insertWithScript (response := response) (f := g) mapped ex resources env.reserved
      cur fp prog.access frame.minimal frame.stack frame.refs.2.2 init item
      (fun s step => runtime s (path.trans step))
  dsimp only at addr tls top' bp' saved script' vector header keep
  subst pc seg
  have exit : ExitFrame p mem base sp fs ret err r :=
    ⟨image, prog.ready.exec, prog.access, prog.write, prog.stack, frame.saved, safe,
      prog.outputs.2.2, fun nz => ⟨outside.2.2 nz, link.2.2 nz⟩,
      frame.slot, frame.one, item.1, frame.alt, frame.endAlt⟩
  have later := Numeric.transfer exit env.reserved env.copy.depth
    ⟨key.1, key.2.2.2.1, safe.storeField 352 24 (by decide)⟩ key.2.2.2.2
    (via.mapped image prog.ready.exec env.reserved.image) keep
  have slot := keep.slot env.reserved env.copy.depth
  have on := (congrArg (BitVec.truncate 32) (slot 112#64 4 (by decide) (by decide))).trans active
  obtain ⟨_, u, trace, site, thread, ⟨rsp, rbp, r12⟩, same⟩ :=
    Eval.Copy.copiedAt (f := flags') (fs := fs) later.image later.exec later.access later.write
      later.alt later.last top' bp' saved env.copy.output.2.1 header on
  refine ⟨array, u, (via.prepend path).append trace,
    ⟨site, thread, ⟨rsp, rbp, r12.trans (script'.trans (script.trans obj))⟩,
      ?_, alloc, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals rw [same]
  · refine ⟨later.kept, ?_, ?_, ?_, ?_, ?_, later.slot, ?_, ?_,
      later.one, later.alt, later.last, ?_, ?_⟩
    · simp (disch := decide) only [References, slot]
      exact frame.refs
    · rw [slot _ _ (by decide) (by decide), frame.depth]
    · rw [slot _ _ (by decide) (by decide), frame.ops]
    · rw [slot _ _ (by decide) (by decide), frame.minimal]
    · rw [slot _ _ (by decide) (by decide), frame.last]
    · rw [slot _ _ (by decide) (by decide), frame.stack]
    · rw [slot _ _ (by decide) (by decide), frame.version]
    · intro a n reg gap
      exact (keep a n ⟨reg.1, reg.2.1, gap.storeField 352 24 (by decide)⟩ reg.2.2).trans
        (frame.prior a n reg gap)
    exact fun img exec span => via.mapped (frame.mapped img exec span) exec span
  · exact header
  · exact vector
  · simp (disch := decide) only [Output.Header, BitVec.add_assoc, BitVec.reduceAdd, slot]
    simpa only [Output.Header, BitVec.add_assoc, BitVec.reduceAdd] using item
  · exact (slot _ _ (by decide) (by decide)).trans cursor
  · exact on
  exact later

end BtcLean.Impl.ISA.X86.Eval.Payload.Initial
