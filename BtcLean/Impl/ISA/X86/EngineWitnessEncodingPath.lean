import BtcLean.Impl.ISA.X86.EngineWitnessEncodingChecks

/-!
  # The x86-64 legacy route to ECDSA key parsing

  Checked claims:
  * The same input key reaches both the encoding check and the
    public-key parser after the two linked nil returns.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8}

/-- Both checks return nil. The final call selects the actual key slice. -/
structure EncodingPath (out t result : State) (method : UInt8) : Prop where
  /-- The two returns pass through the selected receiver and original key. -/
  path : ∃ u w y, EncodingReturned permissions valueFrame t u ∧
    u.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 269 ∧ CheckedTrace permissions u w ∧
    w.pc = btcdAMD64CheckPubKeyEncodingBase ∧ w.regs 0 = out.regs 9 ∧
    w.regs 3 = out.regs 0 ∧ w.regs 1 = out.regs 3 ∧ w.regs 7 = out.regs 1 ∧
    EncodingReturned permissions valueFrame w y ∧
    y.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 306 ∧ CheckedTrace permissions y result
  /-- The linked primitive begins here. -/
  pc : result.pc = btcdAMD64ECDSAPubKeyParsesBase
  /-- The newly pushed link points to the parser's next test. -/
  link : readLE result.mem (valueFrame + 48) 8 = btcdAMD64ParseBaseSigAndPubkeyBase + 331
  /-- RSP points to that link. -/
  stack : result.regs 4 = valueFrame + 48
  /-- The hash method, caller arguments and stack guard survive. -/
  held : EncodingState out result method
  /-- The key slice contains the same three words as at the parser's entry. -/
  args : result.regs 0 = out.regs 0 ∧ result.regs 3 = out.regs 3 ∧ result.regs 1 = out.regs 1

/-- The selected byte parser follows both checked returns into ECDSAPubKeyParses. -/
theorem EncodingEntry.parseKey
    (entry : EncodingEntry m body i sig h signature key s v out t method) :
    ∃ result, EncodingPath out t result method := by
  obtain ⟨u, w, first, back, path, pc, top, vm, ptr, len, cap, link, ready⟩ := entry.keyCall
  have check := entry.parser.context.call.loaded.encoding.after
    (entry.parser.path.kept.trans ready.kept)
  obtain ⟨y, ret, addr, rsp, nil, held⟩ := ready.check entry.parser
    (off := 252) (.inr ⟨rfl, rfl, rfl⟩) check pc top vm link (by decide)
  have code := (entry.parser.code (base := btcdAMD64ParseBaseSigAndPubkeyBase)
    (bytes := btcdAMD64ParseBaseSigAndPubkey) 3 rfl).after held.kept
  obtain ⟨_, result, call, target, stack, bp, g, fs, lo, hi, a, b, c, mem⟩ :=
    invokeKeyParsing code.1 code.2.1 (readable (by decide))
      (writable (by decide) (by decide)) addr rsp nil
  obtain ⟨_, _, _, _, x, n, z, _⟩ := held.saved
  refine ⟨result, ⟨u, w, y, first, back, path, pc, vm, ptr, len, cap, ret, addr, call⟩,
    target, ?_, stack, held.after bp g fs lo hi ?_, a.trans x, b.trans n, c.trans z⟩
  · rw [mem, Scan.read_eight]
  rw [mem]
  apply Framed.write (by decide)
  exact fun _ _ _ => rfl

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
