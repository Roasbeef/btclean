import BtcLean.Impl.ISA.X86.EvalPayloadLoopFrame

/-!
  # One position update with two independent payload buffers

  The reader retains its allocation while the stack owns its copy.
  The opcode position counts tokens, independent of their encoded size.

  Checked claims:
  * Incrementing the opcode position keeps the saved caller, header,
    copied bytes and live words outside the interpreter and helper frames.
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


private theorem oneStep (zero : (readLE m (sp + 108#64) 4).truncate 32 = 0) :
    (readLE (increment m sp) (sp + 108#64) 4).truncate 32 = 1 := by
  rw [increment, Btcd.RiscV.readLE_store32, BitVec.truncate,
    BitVec.setWidth_add _ _ (by decide), ← BitVec.truncate, zero]
  rfl

/-- The copy return and position store preserve the singleton stack
and leave the original caller ready for the next token. -/
theorem afterPosition
    (env : Inputs p live m r base sp low fs err canary data k)
    (setup : Ready p live base sp low fs err canary ret data stop buf token r m s)
    (facts : SavedLoop r sp s.mem)
    (copy : Copied live low (r 7) s.mem out)
    (alloc : StackMove.Allocation (withBuffer live buf token.data.length) p fresh)
    (storage : DataAllocation (withHeader (withBuffer live buf token.data.length) fresh)
      p ptr token.data.length)
    (header : Output.Header out (r 7) fresh (fresh + 24) (fresh + 24))
    (item : Output.Holds out fresh ptr (ptr + word token.data.length) token.data) :
    LoopFrame p live r m low sp fs err ret stop fresh ptr token.data (increment out sp) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, zero, active, last, _, _, _, _, _,
    prior, frame, exit, kept⟩ := setup
  obtain ⟨⟨count, pos⟩, refs, policy, stack, ver⟩ := facts
  have old := copy.slot env.reserved env.copy.depth
  have step := (Eval.Copy.NopWrites.position sp out).slotRead
  have same (off : Word) (j : Nat) (fits : off.toNat + j ≤ 1856)
      (safe : off.toNat + j ≤ 100 ∨ (112 ≤ off.toNat ∧ off.toNat + j ≤ 180) ∨ 192 ≤ off.toNat) :=
    (step off j fits safe).trans (old off j fits)
  have initial (off : Word) (j : Nat) (fits : off.toNat + j ≤ 1856)
      (safe : off.toNat + j ≤ 100 ∨ (112 ≤ off.toNat ∧ off.toNat + j ≤ 180) ∨ 312 ≤ off.toNat) :=
    (same off j fits (by omega)).trans
      (kept.slot env.reserved env.copy.depth off j fits (by omega) (by omega))
  have slot := env.reserved.frame.field 108 4 (by decide)
  have saved := savedAfter env exit kept copy
  have elem : StackMove.Allocation live p fresh := freshPrior alloc fun _ h => .inl h
  have payload : DataAllocation live p ptr token.data.length :=
    freshPrior storage fun _ h => .inl (.inl h)
  refine ⟨?_, ?_, ?_, ?_, oneStep ((congrArg (BitVec.truncate 32)
    (old 108 4 (by decide))).trans pos), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    holdsAfter item payload slot (elem.apart slot).flip, ?_⟩
  · apply saved.after _ ((exit.safe.storeField 108 4 (by decide)).read_store _ _)
      (step _ _ (by decide) (by decide))
    intro off lo hi
    exact step _ _ (by omega) (by omega)
  · simp (disch := decide) only [References, same]
    exact refs
  · rw [same _ _ (by decide) (by decide), zero]
  · simp (disch := decide) only [increment, DisjointRead.read_field, old, count]
  · rw [same _ _ (by decide) (by decide), active]
  · rw [same _ _ (by decide) (by decide), policy]
  · rw [same _ _ (by decide) (by decide), last]
  · rw [initial _ _ (by decide) (by decide), exit.slot]
  · rw [same _ _ (by decide) (by decide), stack]
  · rw [same _ _ (by decide) (by decide), ver]
  · rw [initial _ _ (by decide) (by decide), exit.one]
  · rw [initial _ _ (by decide) (by decide), exit.alt]
  · rw [initial _ _ (by decide) (by decide), exit.last]
  · exact header.after fun i hi =>
      ((env.reserved.away.flip.storeField 108 4 (by decide)).field i 8 hi).read_store _ _
  intro a n region apart
  exact ((apart.storeField 108 4 (by decide)).read_store _ _).trans
    ((copy _ _ region.1 (region.2.1.storeField 16 112 (by decide)) region.2.2).trans
      ((kept.external region.1 region.2.1 apart).trans (frame _ _ apart)))

end BtcLean.Impl.ISA.X86.Eval.Payload
