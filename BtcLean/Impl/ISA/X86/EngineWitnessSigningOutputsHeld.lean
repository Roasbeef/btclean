import BtcLean.Impl.ISA.X86.EngineWitnessSigningOutputsStart

/-!
  # The x86-64 output writer caller slots

  Checked claims:
  * The measured row index and both loop words survive a bounded writer frame.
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
  {output : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word}

/-- The entered output writer has an active record and a complete set of
caller words for reloading the next index after a successful write. -/
structure OutputHeld (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (m : Memory) : Prop where
  /-- The effective inputs and outputs remain installed. -/
  ctx : WireBody tx i hash sig method ptr q m
  /-- The method and index follow the ordinary signing path. -/
  regular : ¬(Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)
  /-- The checked comparison established an active cursor. -/
  active : n < ctx.effective.outputs.val.length
  /-- Both table and count remain spilled. -/
  slots : LoopOutputs m ctx.effective.outputs.val.length
  /-- The loop saved the current index above the marker byte. -/
  index : readLE m (bodySP + 80) 8 = word n

/-- The active output survives every writer effect ending below the
marker byte and preserving the effective signing transaction. -/
theorem OutputHeld.after {limit : Nat} (held : OutputHeld tx i hash sig method ptr q n m)
    (frame : WireFrame m heap limit) (hi : limit ≤ (bodySP + 79).toNat) :
    OutputHeld tx i hash sig method ptr q n heap := by
  have keep {a : Word} {k : Nat} (lo : (bodySP + 79).toNat ≤ a.toNat)
      (high : a.toNat + k ≤ hashPtr.toNat) := frame.upper (hi.trans lo) high
  refine ⟨held.ctx.after frame (hi.trans (by decide)) (keep le_rfl (by decide)),
    held.regular, held.active, ?_, (keep (by decide) (by decide)).trans held.index⟩
  change LoopOutputs heap held.ctx.effective.outputs.val.length
  unfold LoopOutputs
  simp (disch := decide) only [keep]
  exact held.slots

/-- Storing one index preserves the other loop words and all the
earlier transaction fields. -/
theorem OutputCursor.held (cur : OutputCursor tx i hash sig method ptr q n s)
    (active : n < cur.ctx.effective.outputs.val.length)
    (mem : heap = storeLE 8 s.mem (bodySP + 80) (word n)) :
    OutputHeld tx i hash sig method ptr q n heap ∧
    WireWriter heap (SerializerOutputs.bytes cur.ctx.effective n) := by
  subst heap
  have frame : Framed s.mem (storeLE 8 s.mem (bodySP + 80) (word n)) (bodySP + 80) 8 :=
    fun _ _ gap => gap.read_store _ _
  refine ⟨⟨cur.ctx.stack frame (by decide) (by decide)
    (separate (by decide) (by decide) (by decide)), cur.regular, active, ?_, readLE_store64 ..⟩,
      cur.ready.stack frame (by decide) (by decide)⟩
  change LoopOutputs _ cur.ctx.effective.outputs.val.length
  unfold LoopOutputs
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [DisjointRead.read_store]
  exact cur.saved

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
