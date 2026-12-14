import BtcLean.Impl.ISA.X86.EvalNopFrame

/-!
  # The x86-64 loop's live script and dispatch table

  The first push allocates the main stack. Later reader calls need
  the original prevector and script bytes, and each counted OP_NOP
  needs the displacement at dispatch index 18.

  Checked claims:
  * The original inline or external storage still gives the end
    pointer for each call.
  * The remaining script and the pinned dispatch table are present
    in the current interpreter memory.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Copy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap : Memory}
  {base fs sp err ret stack fresh low canary data stop a : Word} {n k : Nat}
  {live : Word → Prop} {s t : State} {out : Memory} {response : State → Option State}
  {bytes : List UInt8}

/-- In addition to the initial push, later OP_NOPs need the live
reader, script and table and permission to read the selected entry. -/
structure NopInputs (p : Permissions) (live : Word → Prop) (m : Memory) (r : Nat → Word)
    (base low sp err data : Word) (len : Nat) : Prop where
  /-- The linked reader survives the first stack allocation. -/
  reader : Span live (base + 0xd3b0) coreAMD64GetOp.size
  /-- The prevector object remains live outside both helper frames and the main stack. -/
  object : Numeric.Outside live low (r 7) (r 6) 32
  /-- The actual script bytes remain live and readable. -/
  script : Numeric.Outside live low (r 7) data len
  /-- The caller can read the full script. -/
  bytes : UserSpan p.readable data len
  /-- The loaded table has the same bias as the interpreter. -/
  table : Mapped (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch m
  /-- The selected OP_NOP displacement is readable. -/
  read : UserSpan p.readable (base + 1094 + 0x45e312#64 + 72#64) 4
  /-- The dispatch table survives calls and stack writes. -/
  alive : Numeric.Outside live low (r 7) (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch.size
  /-- The execution record and optional status writes miss the table. -/
  safe : Numeric.SeparateData r sp err (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch.size

variable {holds : Memory → Prop}

private theorem field (frame : ItemFrame holds p live r m base low sp fs err ret stop fresh heap)
    (region : Numeric.Outside live low (r 7) a n)
    (safe : Numeric.SeparateData r sp err a n) (i j : Nat) (fits : i + j ≤ n) :
    readLE heap (a + word i) j = readLE m (a + word i) j :=
  (frame.prior _ _ (region.field i j fits) (safe.1.field i j fits)).trans
    (pending_read m (safe.2.field i j fits))

private theorem byte (frame : ItemFrame holds p live r m base low sp fs err ret stop fresh heap)
    (region : Numeric.Outside live low (r 7) a n)
    (safe : Numeric.SeparateData r sp err a n) (i : Nat) (hi : i < n) :
    heap (a + word i) = m (a + word i) := by
  have eq := field frame region safe i 1 (by omega)
  rw [BtcLean.Impl.Btcd.RiscV.readByte, BtcLean.Impl.Btcd.RiscV.readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The linked jump table is unchanged at each OP_NOP dispatch. -/
theorem ItemFrame.table
    (frame : ItemFrame holds p live r m base low sp fs err ret stop fresh heap)
    (inputs : NopInputs p live m r base low sp err data n) :
    Mapped (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch heap :=
  fun i hi => (byte frame inputs.alive inputs.safe i hi).trans (inputs.table i hi)

/-- The original prevector still computes the same script end and
the unread suffix matches the bytes after the current cursor. -/
theorem ItemFrame.inputs
    (frame : ItemFrame holds p live r m base low sp fs err ret stop fresh heap)
    (prog : Program p m base sp fs err canary ret r data stop bytes)
    (inputs : NopInputs p live m r base low sp err data bytes.length)
    (more : k < bytes.length) :
    EndAt heap (r 6) stop ∧ ScriptRange heap (data + word k) stop (bytes.drop k) ∧
      Reader p heap base sp fs (data + word k) (bytes.drop k).length := by
  have view := prog.view.after (byte frame inputs.script prog.script)
  have ptr : readLE heap (r 6) 8 = readLE m (r 6) 8 := by
    simpa [word] using field frame inputs.object prog.object 0 8 (by decide)
  have storage : Storage heap (r 6) data bytes.length := by
    unfold Storage
    erw [ptr, field frame inputs.object prog.object 28 4 (by decide)]
    exact prog.storage
  have h := prog.reader
  have len : k + (bytes.drop k).length ≤ bytes.length := by rw [List.length_drop]; omega
  exact ⟨storage.endAt view, view.drop (by omega),
    ⟨frame.reader, h.exec, h.safe, ⟨h.script.1.field k _ len, h.script.2.1.field k _ len,
      h.script.2.2.field k _ len⟩, inputs.bytes.field k 1 more, h.read, h.write, h.key⟩⟩

/-- The linked jump table is unchanged at each OP_NOP dispatch. -/
theorem NopFrame.table (frame : NopFrame p live r m base low sp fs err ret stop fresh heap)
    (inputs : NopInputs p live m r base low sp err data n) :
    Mapped (base + 1094 + 0x45e312#64) coreAMD64EvalDispatch heap :=
  frame.toItem.table inputs

/-- The original prevector still computes the same script end and
the unread suffix matches the bytes after the current cursor. -/
theorem NopFrame.inputs (frame : NopFrame p live r m base low sp fs err ret stop fresh heap)
    (prog : Program p m base sp fs err canary ret r data stop bytes)
    (inputs : NopInputs p live m r base low sp err data bytes.length)
    (more : k < bytes.length) :
    EndAt heap (r 6) stop ∧ ScriptRange heap (data + word k) stop (bytes.drop k) ∧
      Reader p heap base sp fs (data + word k) (bytes.drop k).length := by
  exact frame.toItem.inputs prog inputs more

end BtcLean.Impl.ISA.X86.Eval.Copy
