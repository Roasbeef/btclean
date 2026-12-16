import BtcLean.Impl.ISA.X86.EngineWitnessSigningOutputsHeld

/-!
  # The x86-64 active serializer output

  Checked claims:
  * A successful signed comparison reaches the actual measured index spill.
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

/-- The reached output call site after saving the active index. -/
structure OutputSite (tx : Tx) (i : Nat) (hash sig : List UInt8) (method : UInt8)
    (ptr : Word) (q : State) (n : Nat) (s : State) : Prop where
  /-- The working vector, index, count and original caller remain live. -/
  held : OutputHeld tx i hash sig method ptr q n s.mem
  /-- The earlier payload is complete through the preceding output. -/
  ready : WireWriter s.mem (SerializerOutputs.bytes held.ctx.effective n)
  /-- The next instruction reads this index from the saved table. -/
  pc : s.pc = btcdAMD64TxEncodeBodyBase + 621
  /-- The body caller and thread remain intact. -/
  caller : s.regs 4 = bodySP ∧ s.regs 5 = bodySP + 112 ∧ s.regs 14 = 0x6000 ∧
    s.fsBase = q.fsBase ∧ s.regs 46 = 0 ∧ s.regs 47 = 0
  /-- Both pointer registers and the index identify the same working output. -/
  slice : s.regs 2 = signingSP + 72 ∧ s.regs 11 = readLE s.mem (signingSP + 72 + 32) 8 ∧
    s.regs 0 = word n

/-- An active output reaches the actual save and the linked table read
with the same earlier writer prefix. -/
theorem OutputCursor.save (cur : OutputCursor tx i hash sig method ptr q n s)
    (active : n < cur.ctx.effective.outputs.val.length) :
    ∃ u, CheckedTrace cur.ctx.space.outputs.grant s u ∧
      OutputSite tx i hash sig method ptr q n u := by
  obtain ⟨t, prior, loc, regs, tls, same⟩ := cur.test
  rw [ite_eq_left active] at loc
  have img := SigningSerial.bodyEncoder cur.ready.linked
  rw [← same] at img
  obtain ⟨_, u, run, pc, kept, fs, mem⟩ :=
    serializerOutputsSave (p := cur.ctx.space.outputs.grant)
      (sp := bodySP) (f := t.flags) (fs := t.fsBase) img.1 img.2.1
      ((writable (by decide) (by decide)).mono
        (fun a h => ⟨h.1, (CloneOutput.prior cur.ctx.space).2.2 a h.2⟩))
      ((congrFun regs 4).trans cur.caller.1)
  rw [← loc] at run
  rw [same, regs, cur.index] at mem
  obtain ⟨held, ready⟩ := cur.held active mem
  refine ⟨u, prior.trans run, held, ready, pc, ?_, ?_⟩
  · rw [kept, regs, fs, tls]
    exact cur.caller
  rw [kept, regs, mem, DisjointRead.read_store
    (separate (by decide) (by decide) (by decide))]
  exact ⟨cur.slice.1, cur.slice.2.1, cur.index⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
