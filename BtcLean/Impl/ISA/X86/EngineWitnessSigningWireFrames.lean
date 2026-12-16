import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireEnter

/-!
  # Preservation of both x86-64 writer links

  Checked claims:
  * The nested outpoint saves preserve the caller and its incoming link.
  * Effects bounded by the saved BP leave all outpoint spills intact.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- The actual outpoint prologue preserves the link to the input
writer and saves the caller's BP and live arguments. -/
theorem PointInvocation.saved (inv : PointInvocation tx i hash sig method ptr q n t) :
    WirePointSlots (pointSaved t.mem wirePointSP t.regs) (t.regs 6) := by
  have link : readLE t.mem (wirePointSP + 40) 8 = btcdAMD64WriteTxInBufBase + 69 := by
    rw [← inv.link, inv.caller.1]; rfl
  unfold WirePointSlots pointSaved
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight,
    inv.caller.2.1, inv.writer.1, inv.writer.2, inv.slice.1, inv.slice.2.2, link,
    and_self]

/-- The saved BP at the end of the outpoint frame starts the stable
interval containing every word needed for its return. -/
theorem WirePointSlots.keep {row : Word} (saved : WirePointSlots m row)
    (frame : WireFrame m heap n) (hi : n ≤ (wirePointSP + 32).toNat) :
    WirePointSlots heap row := by
  have keep {a : Word} {k : Nat} (lo : (wirePointSP + 32).toNat ≤ a.toNat)
      (high : a.toNat + k ≤ hashPtr.toNat) := frame.upper (hi.trans lo) high
  unfold WirePointSlots
  simp (disch := decide) only [keep]
  exact saved

/-- The writer and all caller slots stay available while either field
of an outpoint is being sent. -/
structure PointLive (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (prior : List UInt8) (m : Memory) : Prop where
  /-- The working record and input index are unchanged. -/
  held : InputHeld tx i hash sig method ptr q n m
  /-- The hash carries the prefix received so far. -/
  ready : WireWriter m prior
  /-- The outpoint arguments and link are still present. -/
  point : WirePointSlots m (TxCopy.row (TxCopy.position i n method.toUInt32))
  /-- The input writer arguments and link are also unchanged. -/
  input : WireInputSlots m (TxCopy.row (TxCopy.position i n method.toUInt32))

/-- The checked outpoint saves supply both nested frames. -/
theorem PointInvocation.live (inv : PointInvocation tx i hash sig method ptr q n t)
    (mem : heap = pointSaved t.mem wirePointSP t.regs) :
    PointLive tx i hash sig method ptr q n (SerializerInputs.bytes inv.held.ctx.effective n)
      heap := by
  have frame : Framed t.mem heap wirePointSP 104 := mem.symm ▸ pointSaved_frame _ _ _
  refine ⟨inv.held.stack frame (by decide) (by decide), inv.ready.stack frame (by decide)
    (by decide), ?_, ?_⟩
  · rw [← inv.record, mem]; exact inv.saved
  rw [← inv.record]
  exact inv.input.keep (WireFrame.stack frame (by decide) (by decide)) (by decide)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
