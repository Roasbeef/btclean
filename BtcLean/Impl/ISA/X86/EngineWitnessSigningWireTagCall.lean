import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagEntry

/-!
  # The measured x86-64 signing-method arguments

  Checked claims:
  * The nil branch in the callback selects BinaryWrite with a full uint32 method.
  * The argument copy and pushed link retain both actual writer words.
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

variable {sp : Word} {origin : Memory}

/-- The two nil words from the transaction return select the
four-byte method copy, reload the original writer, and dispatch
through the actual linked call with return address +118. -/
theorem EncoderReturned.tagCall (state : EncoderReturned origin method prior v)
    (prev : permissions.Within p) :
    ∃ s, CheckedTrace p v s ∧ TagEntry origin method prior s ∧ s.fsBase = v.fsBase := by
  have img := SigningSerial.callback state.data.ready.linked
  have ex : UserSpan p.executable btcdAMD64CalcSignatureHashFuncBase
      btcdAMD64CalcSignatureHashFunc.size :=
    img.2.1.mono fun a h => ⟨h.1, prev.1 a h.2⟩
  obtain ⟨sp, bp, gor, low, high⟩ := state.caller
  obtain ⟨_, a, path, pc, top, base, thread, seg, lo, hi, mem⟩ :=
    wireTagLoad (p := p) (r := v.regs) (f := v.flags) (fs := v.fsBase)
      img.1 ex (cloneRead prev (by decide)) (wireWritable prev (by decide) (by decide))
      sp state.result.1
  rw [← state.pc] at path
  have frame : Framed v.mem a.mem (encodeSP + 60) 4 := by
    rw [mem]
    exact fun _ _ gap => gap.read_store _ _
  have data := state.data.stack frame (by decide) (by decide)
  have upper := state.upper.keep frame (by decide)
  have tag : (readLE a.mem (encodeSP + 60) 4).truncate 32 = method.toUInt32.toBitVec := by
    rw [mem]
    erw [Btcd.RiscV.readLE_store32]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    simpa using state.tag
  obtain ⟨_, s, call, pos, stack, saved, g, fs, l, h, table, receiver, order, obj,
      typ, arg, out⟩ :=
    wireTagCall (p := p) (r := a.regs) (f := a.flags) (fs := a.fsBase)
      (SigningSerial.callback data.ready.linked).1 ex
      (cloneRead prev (by decide)) (wireWritable prev (by decide) (by decide)) top
  rw [← pc] at call
  have push : Framed a.mem s.mem encodeSP 8 := by
    rw [out]
    exact fun _ _ gap => gap.read_store _ _
  refine ⟨s, path.trans call, ⟨data.stack push (by decide) (by decide), upper.keep push (by decide),
    pos, ?_, ⟨stack, saved.trans (base.trans bp), g.trans (thread.trans gor),
      l.trans (lo.trans low), h.trans (hi.trans high)⟩,
    ⟨table.trans upper.2.2.1, receiver.trans upper.2.2.2.1⟩, ⟨order, obj⟩,
    typ, arg, ?_⟩, fs.trans seg⟩
  · rw [out]
    exact Scan.read_eight _ _ _
  rw [arg, push _ _ (separate (by decide) (by decide) (by decide))]
  exact tag

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
