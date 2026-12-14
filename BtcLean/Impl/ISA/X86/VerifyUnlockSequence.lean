import BtcLean.Impl.ISA.X86.VerifySplitInputs
import BtcLean.Impl.ISA.X86.EvalPayloadSequence

/-!
  # A sequence of unlocking pushes in x86-64 VerifyScript

  The first interpreter begins with an empty stack. Its successful
  return depends on complete pushes and the size limits, independently
  of the truth value of any payload.

  Checked claims:
  * The reader, insertions, cleanup and checked RET reach +324.
  * The owned stack contains the decoded data in script order.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary move fresh ptr buf data stop ret array address : Word}
  {live remaining : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8}

variable {src endSig : Word} {op : UInt8} {tail program : List UInt8}
  {tokens : List Script.Token} {items : StackItems.Items} {count : Nat}

/-- The service responds to reached calls in the unlocking interpreter,
including reader cleanup at the end of the sequence. -/
def UnlockRuntime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias move sp low fs canary src endSig : Word) (r : Nat → Word) (f : Flags)
    (m : Memory) (program : List UInt8) (tokens : List Script.Token) : Prop :=
  let base := bias + coreAMD64VerifyScriptBase
  ∀ s, CheckedTrace p ⟨base, r, f, m, fs⟩ s → EvalCall base sp fs r 324 (r 7) 2176 s →
    Eval.Payload.Sequence.Runtime p live response bias move sp low fs (r 9) canary
      (base + 324) src endSig s.regs s.flags s.mem program tokens

/-- The actual first call, ordered interpreter steps, reader release,
RET and result share the same entry, allocations and final state. -/
def UnlockedSequence (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias move sp low fs canary src endSig : Word) (r : Nat → Word) (f : Flags)
    (m : Memory) (program : List UInt8) (array : Word) (count : Nat)
    (items : StackItems.Items) (t : State) : Prop :=
  let base := bias + coreAMD64VerifyScriptBase
  ∃ s back last,
    CheckedTrace p ⟨base, r, f, m, fs⟩ s ∧ UnlockingCall base sp fs canary r m s ∧
    Eval.Payload.Sequence.Reached p live response bias move sp low fs src endSig
      program s array count items back ∧
    CheckedTrace p back last ∧ firstDecode (parcels last.mem last.pc) 15 = some (.ret, 1) ∧
    CheckedStep p last t ∧
    Eval.Payload.Sequence.Success p live s.regs sp low fs (r 9) (base + 324) array count
      items s.mem t

/-- A nonempty scriptSig of data pushes reaches VerifyScript+324
with its original payloads in order, including false payloads. -/
theorem unlock_sequence
    (seq : Spend.PushSequence (op :: tail) tokens) (small : (op :: tail).length ≤ 10000)
    (depth : tokens.length ≤ 1000)
    (ctx : Context p m bias sp fs (r 9) canary)
    (warm : WitnessReady p m bias sp) (stack : r 4 = sp + 2632) (off : r 1 = 0)
    (unlock : Locking p m (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 7)
      src endSig (op :: tail))
    (obj : Span live (r 7) 32) (objGap : DisjointRead low 136 (r 7) 32)
    (span : Span live src (op :: tail).length)
    (gap : DisjointRead low 136 src (op :: tail).length)
    (read : UserSpan p.readable src (op :: tail).length)
    (reader : Span live (bias + coreAMD64EvalScriptBase + 0xd3b0)
      TokenizerImages.coreAMD64GetOp.size)
    (res : Zero p live remaining m bias sp low fs canary r)
    (runtime : UnlockRuntime p live response bias move sp low fs canary src endSig
      r f m (op :: tail) tokens) :
    ∃ array count items t,
      UnlockedSequence p live response bias move sp low fs canary src endSig
        r f m (op :: tail) array count items t ∧
      items.map Prod.snd = tokens.map Script.Token.data := by
  obtain ⟨_, s, path, start⟩ := reachUnlocking (f := f) ctx warm stack (by rw [off]; rfl)
  obtain ⟨prog, env, nulls, apart, policy, entry⟩ :=
    res.unlockInputs ctx off unlock span gap read reader path start
  have object : Eval.Numeric.Outside live low (s.regs 7) (s.regs 6) 32 := by
    rw [start.1.2.2.2.2.2.1, start.1.2.2.2.2.2.2.1]
    exact ⟨obj, objGap, unlock.object.1.storeField 1984 24 (by decide)⟩
  have result := Eval.Payload.returns_sequence prog env nulls apart object small policy seq
    depth (runtime s path start.1)
  dsimp only at result
  rw [entry] at result
  obtain ⟨array, count, items, back, run, order, last, t, trace, retOp, step, done⟩ := result
  exact ⟨array, count, items, t, ⟨s, back, last, path, start, run, trace, retOp, step, done⟩,
    order⟩

end BtcLean.Impl.ISA.X86.Verify
